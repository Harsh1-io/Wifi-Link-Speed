package com.superscan

import android.Manifest
import android.annotation.SuppressLint
import android.app.Activity
import android.content.BroadcastReceiver
import android.content.Context
import android.content.Intent
import android.content.IntentFilter
import android.content.pm.PackageManager
import android.content.res.Resources
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RectF
import android.graphics.drawable.GradientDrawable
import android.net.ConnectivityManager
import android.net.Network
import android.net.NetworkCapabilities
import android.net.NetworkRequest
import android.net.wifi.ScanResult
import android.net.wifi.WifiInfo
import android.net.wifi.WifiManager
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.util.AttributeSet
import android.view.Gravity
import android.view.View
import android.view.View.MeasureSpec
import android.view.ViewGroup
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.TextView
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.exp
import kotlin.math.max
import kotlin.math.min
import kotlin.math.roundToInt
import kotlin.math.sin

/* ------------------------------------------------------------------ */
/*  API level pins                                                    */
/* ------------------------------------------------------------------ */

private const val API_M = 23
private const val API_Q = 29
private const val API_R = 30
private const val API_T = 33
private const val API_U = 34

private const val FLAG_NOT_EXPORTED = 4
private const val PERM_NEARBY_WIFI = "android.permission.NEARBY_WIFI_DEVICES"

private const val STD_UNKNOWN = 0
private const val STD_LEGACY  = 1
private const val STD_11N     = 4
private const val STD_11AC    = 5
private const val STD_11AX    = 6
private const val STD_11AD    = 7
private const val STD_11BE    = 8
private const val STD_11AZ    = 9

private const val INVALID_MLO_LINK_ID = -1
private const val NO_RSSI = -127
private const val NULL_BSSID = "02:00:00:00:00:00"

/* ------------------------------------------------------------------ */
/*  Null-safe primitive readers                                       */
/* ------------------------------------------------------------------ */

private inline fun iOrNull(block: () -> Int?): Int? = runCatching(block).getOrNull()
private inline fun iOr(block: () -> Int?, fallback: Int): Int = iOrNull(block) ?: fallback

/* ------------------------------------------------------------------ */
/*  Palette + helpers                                                 */
/* ------------------------------------------------------------------ */

private val BG     = 0xFF0B0F14.toInt()
private val CARD   = 0xFF151B23.toInt()
private val TRACK  = 0xFF232C38.toInt()
private val TXT    = 0xFFE8EEF6.toInt()
private val MUTED  = 0xFF8A97A8.toInt()
private val WARN   = 0xFFFF5252.toInt()
private val OK     = 0xFF3DDC84.toInt()
private val ACCENT = 0xFF6FB4FF.toInt()
private val VIOLET = 0xFF9B8CFF.toInt()
private val AMBER  = 0xFFFFC107.toInt()
private val OFF    = 0xFF3A4653.toInt()

private val MATCH = ViewGroup.LayoutParams.MATCH_PARENT
private val WRAP  = ViewGroup.LayoutParams.WRAP_CONTENT

private val DENSITY: Float = Resources.getSystem().displayMetrics.density
private fun dpx(v: Float): Float = v * DENSITY

private fun qualityColor(t: Float): Int {
    val tt = t.coerceIn(0f, 1f)
    return Color.HSVToColor(floatArrayOf(120f * tt, 0.74f, 0.99f))
}

private fun widthMhz(w: Int): Int = when (w) {
    0 -> 20; 1 -> 40; 2 -> 80; 3 -> 160; 4 -> 160; 5 -> 320; else -> 20
}

data class Sample(val t: Long, val mbps: Int, val drop: Boolean)

private class LinkSnapshot {
    var ssid: String? = null
    var bssid: String? = null
    var rssi: Int = NO_RSSI
    var frequency: Int = 0
    var standard: Int = STD_UNKNOWN
    var rxMbps: Int = 0
    var txMbps: Int = 0
    var legacyMbps: Int = 0
    var maxRxMbps: Int = 0
    var maxTxMbps: Int = 0
    var mloLinks: Int = 0
    var mloLinkId: Int = INVALID_MLO_LINK_ID
    var capabilities: String? = null
    var channelWidth: Int = -1
    var matched: Boolean = false
    var sources: String = ""

    val speedMbps: Int get() = maxOf(rxMbps, txMbps).takeIf { it > 0 } ?: legacyMbps
    val ceilingMbps: Int get() = maxOf(maxRxMbps, maxTxMbps)
    val hasSignal: Boolean get() = rssi > NO_RSSI
    val hasSpeed: Boolean get() = speedMbps > 0
}

/* ------------------------------------------------------------------ */
/*  Activity                                                          */
/* ------------------------------------------------------------------ */

@Suppress("DEPRECATION")
class WifiLinkSpeedActivity : Activity() {

    private companion object {
        const val REQ_PERMS = 41
        const val SAMPLE_MS = 1000L
        const val WINDOW_MS = 60_000L
        const val SCAN_EVERY = 5
    }

    private lateinit var wifiManager: WifiManager
    private lateinit var cm: ConnectivityManager
    private val handler = Handler(Looper.getMainLooper())

    private lateinit var ssidView: TextView
    private lateinit var subView: TextView
    private lateinit var diagView: TextView
    private lateinit var chipRow: LinearLayout
    private lateinit var radioRow: LinearLayout
    private lateinit var dial: SpeedDialView
    private lateinit var dropView: TextView
    private lateinit var history: SpeedHistoryView
    private lateinit var bucketBar: SignalBucketBar
    private lateinit var rssiReadout: TextView
    private lateinit var overlapBar: ScoreBar
    private lateinit var overlapCaption: TextView

    private val samples = ArrayList<Sample>()
    private var tick = 0
    private var lastSpeed = -1
    private var scanResults: List<ScanResult> = emptyList()
    private var running = false

    private var overlapCount = 0
    private var coChannelCount = 0

    private val scanReceiver = object : BroadcastReceiver() {
        override fun onReceive(c: Context?, i: Intent?) = refreshScans()
    }

    private val sampler = object : Runnable {
        override fun run() {
            sampleOnce()
            if (running) handler.postDelayed(this, SAMPLE_MS)
        }
    }

    private val netCallback = object : ConnectivityManager.NetworkCallback() {
        override fun onAvailable(network: Network) { handler.post { sampleOnce() } }
        override fun onLost(network: Network) { handler.post { sampleOnce() } }
    }

    /* ---------------------------- lifecycle ---------------------------- */

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        wifiManager = applicationContext.getSystemService(Context.WIFI_SERVICE) as WifiManager
        cm = getSystemService(Context.CONNECTIVITY_SERVICE) as ConnectivityManager
        setContentView(buildUi())
        buildRadioSupportRow()
        ensurePermissions()
    }

    override fun onStart() {
        super.onStart()
        val filter = IntentFilter(WifiManager.SCAN_RESULTS_AVAILABLE_ACTION)
        if (Build.VERSION.SDK_INT >= API_T) {
            registerReceiver(scanReceiver, filter, FLAG_NOT_EXPORTED)
        } else {
            registerReceiver(scanReceiver, filter)
        }
        runCatching {
            cm.registerNetworkCallback(
                NetworkRequest.Builder()
                    .addTransportType(NetworkCapabilities.TRANSPORT_WIFI)
                    .build(),
                netCallback
            )
        }
        running = true
        handler.post(sampler)
    }

    override fun onStop() {
        running = false
        handler.removeCallbacks(sampler)
        runCatching { unregisterReceiver(scanReceiver) }
        runCatching { cm.unregisterNetworkCallback(netCallback) }
        super.onStop()
    }

    /* ------------------------------ UI -------------------------------- */

    private fun buildUi(): View {
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(BG)
            setPadding(dpx(12f).toInt(), dpx(10f).toInt(), dpx(12f).toInt(), dpx(14f).toInt())
        }

        /* ---- header ---- */
        val header = card("CONNECTED ACCESS POINT")
        ssidView = TextView(this).apply {
            text = "—"
            setTextColor(TXT)
            textSize = 20f
            setTypeface(typeface, android.graphics.Typeface.BOLD)
            maxLines = 1
            ellipsize = android.text.TextUtils.TruncateAt.END
        }
        subView = TextView(this).apply {
            text = ""
            setTextColor(MUTED)
            textSize = 11f
            setPadding(0, dpx(1f).toInt(), 0, dpx(4f).toInt())
        }
        diagView = TextView(this).apply {
            text = ""
            setTextColor(OFF)
            textSize = 9f
            setPadding(0, dpx(4f).toInt(), 0, 0)
            maxLines = 2
        }
        chipRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        radioRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(0, dpx(5f).toInt(), 0, 0)
        }
        header.addView(ssidView)
        header.addView(subView)
        header.addView(chipRow)
        header.addView(diagView)
        header.addView(radioRow)
        root.addView(header)

        /* ---- link speed ---- */
        val speedCard = card("LINK SPEED  ·  LIVE")
        dial = SpeedDialView(this)
        speedCard.addView(dial, LinearLayout.LayoutParams(MATCH, dpx(230f).toInt()))
        dropView = TextView(this).apply {
            text = ""
            setTextColor(OK)
            textSize = 11f
            gravity = Gravity.CENTER
            setPadding(0, dpx(2f).toInt(), 0, 0)
        }
        speedCard.addView(dropView)

        history = SpeedHistoryView(this)
        val histLp = LinearLayout.LayoutParams(MATCH, dpx(72f).toInt())
        histLp.topMargin = dpx(6f).toInt()
        speedCard.addView(history, histLp)
        root.addView(speedCard)

        /* ---- signal ---- */
        val sigCard = card("SIGNAL LEVEL BUCKETS")
        bucketBar = SignalBucketBar(this)
        sigCard.addView(bucketBar, LinearLayout.LayoutParams(MATCH, dpx(92f).toInt()))
        rssiReadout = TextView(this).apply {
            text = "—"
            setTextColor(MUTED)
            textSize = 11f
            gravity = Gravity.CENTER
        }
        sigCard.addView(rssiReadout)
        root.addView(sigCard)

        /* ---- overlap ---- */
        val ovCard = card("CHANNEL OVERLAP SCORE")
        overlapBar = ScoreBar(this)
        ovCard.addView(overlapBar, LinearLayout.LayoutParams(MATCH, dpx(50f).toInt()))
        overlapCaption = TextView(this).apply {
            text = "100 = clear air  ·  0 = saturated"
            setTextColor(MUTED)
            textSize = 11f
            setPadding(0, dpx(2f).toInt(), 0, 0)
            maxLines = 2
        }
        ovCard.addView(overlapCaption)
        root.addView(ovCard)

        return ScrollView(this).apply {
            addView(root)
            setBackgroundColor(BG)
            isFillViewport = true
        }
    }

    private fun buildRadioSupportRow() {
        if (Build.VERSION.SDK_INT < API_T) {
            radioRow.addView(chip("radio caps need API 33", MUTED))
            return
        }
        val pairs: List<Pair<Int, String>> = listOf(
            STD_11BE to "11be", STD_11AX to "11ax",
            STD_11AC to "11ac", STD_11N  to "11n"
        )
        pairs.forEach { pair ->
            val supported = runCatching {
                wifiManager.isWifiStandardSupported(pair.first)
            }.getOrDefault(false)
            radioRow.addView(chip(pair.second, if (supported) OK else OFF))
        }
    }

    private fun card(title: String): LinearLayout {
        val c = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dpx(12f).toInt(), dpx(9f).toInt(), dpx(12f).toInt(), dpx(11f).toInt())
            background = GradientDrawable().apply {
                cornerRadius = dpx(15f)
                setColor(CARD)
                setStroke(dpx(1f).toInt(), 0xFF1E2733.toInt())
            }
        }
        c.layoutParams = LinearLayout.LayoutParams(MATCH, WRAP).apply {
            bottomMargin = dpx(8f).toInt()
        }
        c.addView(TextView(this).apply {
            text = title
            setTextColor(MUTED)
            textSize = 10f
            letterSpacing = 0.12f
            setPadding(0, 0, 0, dpx(5f).toInt())
        })
        return c
    }

    private fun chip(label: String, color: Int): TextView = TextView(this).apply {
        text = label
        setTextColor(color)
        textSize = 10f
        setPadding(dpx(8f).toInt(), dpx(3f).toInt(), dpx(8f).toInt(), dpx(3f).toInt())
        background = GradientDrawable().apply {
            cornerRadius = dpx(16f)
            setColor(Color.argb(30, Color.red(color), Color.green(color), Color.blue(color)))
            setStroke(
                dpx(1f).toInt(),
                Color.argb(110, Color.red(color), Color.green(color), Color.blue(color))
            )
        }
        layoutParams = LinearLayout.LayoutParams(WRAP, WRAP).apply { rightMargin = dpx(5f).toInt() }
    }

    /* --------------------------- permissions --------------------------- */

    private fun hasLocationPermission(): Boolean =
        Build.VERSION.SDK_INT < API_M ||
            checkSelfPermission(Manifest.permission.ACCESS_FINE_LOCATION) ==
            PackageManager.PERMISSION_GRANTED

    private fun ensurePermissions() {
        if (Build.VERSION.SDK_INT < API_M) return
        val need = ArrayList<String>()
        need.add(Manifest.permission.ACCESS_FINE_LOCATION)
        if (Build.VERSION.SDK_INT >= API_T) need.add(PERM_NEARBY_WIFI)
        val missing = need.filter { checkSelfPermission(it) != PackageManager.PERMISSION_GRANTED }
        if (missing.isNotEmpty()) requestPermissions(missing.toTypedArray(), REQ_PERMS)
    }

    override fun onRequestPermissionsResult(
        requestCode: Int,
        permissions: Array<out String>,
        grantResults: IntArray
    ) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults)
        refreshScans()
        sampleOnce()
    }

    /* ---------------------------- sampling ----------------------------- */

    @SuppressLint("MissingPermission")
    private fun refreshScans() {
        scanResults = runCatching { wifiManager.scanResults }.getOrNull() ?: emptyList()
    }

    @SuppressLint("MissingPermission")
    private fun managerWifiInfo(): WifiInfo? =
        runCatching { wifiManager.connectionInfo }.getOrNull()

    @SuppressLint("MissingPermission")
    private fun transportWifiInfo(): WifiInfo? {
        var found: WifiInfo? = null
        runCatching {
            cm.allNetworks.forEach { n ->
                if (found != null) return@forEach
                val caps = cm.getNetworkCapabilities(n) ?: return@forEach
                if (caps.hasTransport(NetworkCapabilities.TRANSPORT_WIFI)) {
                    val ti = caps.transportInfo
                    if (ti is WifiInfo) found = ti
                }
            }
        }
        return found
    }

    private fun ssidOf(i: WifiInfo?): String? {
        val s = runCatching { i?.ssid }.getOrNull()?.trim('"')
        return s?.takeIf { it.isNotEmpty() && it != "<unknown ssid>" }
    }

    private fun bssidOf(i: WifiInfo?): String? {
        val b = runCatching { i?.bssid }.getOrNull()
        return b?.takeIf { it.isNotEmpty() && it != NULL_BSSID }
    }

    @SuppressLint("MissingPermission")
    private fun collect(): LinkSnapshot? {
        val mgr = managerWifiInfo()
        val tpt = transportWifiInfo()

        val snap = LinkSnapshot()
        val used = ArrayList<String>()
        var fromManager = false
        var fromTransport = false

        val ssidM = ssidOf(mgr)
        val ssidT = ssidOf(tpt)
        snap.ssid = ssidM ?: ssidT
        if (ssidM != null) fromManager = true else if (ssidT != null) fromTransport = true

        val bssidM = bssidOf(mgr)
        val bssidT = bssidOf(tpt)
        snap.bssid = bssidM ?: bssidT
        if (bssidM != null) fromManager = true else if (bssidT != null) fromTransport = true

        val freqM = iOr({ mgr?.frequency }, 0)
        if (freqM > 0) { snap.frequency = freqM; fromManager = true } else {
            val freqT = iOr({ tpt?.frequency }, 0)
            if (freqT > 0) { snap.frequency = freqT; fromTransport = true }
        }

        if (Build.VERSION.SDK_INT >= API_R) {
            val stdM = iOr({ mgr?.wifiStandard }, 0)
            if (stdM != 0) { snap.standard = stdM; fromManager = true } else {
                val stdT = iOr({ tpt?.wifiStandard }, 0)
                if (stdT != 0) { snap.standard = stdT; fromTransport = true }
            }
        }

        val rssiM = iOr({ mgr?.rssi }, NO_RSSI)
        if (rssiM > NO_RSSI) { snap.rssi = rssiM; fromManager = true } else {
            val rssiT = iOr({ tpt?.rssi }, NO_RSSI)
            if (rssiT > NO_RSSI) { snap.rssi = rssiT; fromTransport = true }
        }

        if (Build.VERSION.SDK_INT >= API_Q) {
            val rxm = iOr({ mgr?.rxLinkSpeedMbps }, 0).coerceAtLeast(0)
            val txm = iOr({ mgr?.txLinkSpeedMbps }, 0).coerceAtLeast(0)
            if (rxm > 0 || txm > 0) {
                snap.rxMbps = rxm; snap.txMbps = txm; fromManager = true
            } else {
                val rxt = iOr({ tpt?.rxLinkSpeedMbps }, 0).coerceAtLeast(0)
                val txt = iOr({ tpt?.txLinkSpeedMbps }, 0).coerceAtLeast(0)
                if (rxt > 0 || txt > 0) {
                    snap.rxMbps = rxt; snap.txMbps = txt; fromTransport = true
                }
            }
        }

        val legM = iOr({ mgr?.linkSpeed }, 0).coerceAtLeast(0)
        if (legM > 0) { snap.legacyMbps = legM; fromManager = true } else {
            val legT = iOr({ tpt?.linkSpeed }, 0).coerceAtLeast(0)
            if (legT > 0) { snap.legacyMbps = legT; fromTransport = true }
        }

        if (Build.VERSION.SDK_INT >= API_R) {
            val mxr = iOr({ mgr?.maxSupportedRxLinkSpeedMbps }, 0).coerceAtLeast(0)
            val mxt = iOr({ mgr?.maxSupportedTxLinkSpeedMbps }, 0).coerceAtLeast(0)
            if (mxr > 0 || mxt > 0) {
                snap.maxRxMbps = mxr; snap.maxTxMbps = mxt; fromManager = true
            } else {
                snap.maxRxMbps = iOr({ tpt?.maxSupportedRxLinkSpeedMbps }, 0).coerceAtLeast(0)
                snap.maxTxMbps = iOr({ tpt?.maxSupportedTxLinkSpeedMbps }, 0).coerceAtLeast(0)
            }
        }

        if (Build.VERSION.SDK_INT >= API_U) {
            val src = if (snap.ssid != null) (mgr ?: tpt) else (tpt ?: mgr)
            val links = runCatching { src?.affiliatedMloLinks }.getOrNull()
            if (links != null) {
                snap.mloLinks = links.size
                snap.mloLinkId = iOr({ src?.apMloLinkId }, INVALID_MLO_LINK_ID)
            }
        }

        val match = scanResults.firstOrNull { r ->
            (snap.bssid != null && r.BSSID == snap.bssid) ||
                (snap.ssid != null && r.SSID == snap.ssid) ||
                (snap.frequency > 0 && r.frequency == snap.frequency &&
                    snap.ssid == null && snap.bssid == null)
        }
        if (match != null) {
            snap.matched = true
            if (snap.ssid == null) snap.ssid = match.SSID?.takeIf { it.isNotEmpty() }
            if (snap.bssid == null) snap.bssid = match.BSSID
            if (snap.rssi <= NO_RSSI) snap.rssi = match.level
            if (snap.frequency <= 0) snap.frequency = match.frequency
            if (snap.standard == STD_UNKNOWN && Build.VERSION.SDK_INT >= API_R) {
                snap.standard = runCatching { match.wifiStandard }.getOrDefault(STD_UNKNOWN)
            }
            snap.capabilities = match.capabilities
            snap.channelWidth = match.channelWidth
        }

        if (snap.ssid == null && snap.frequency <= 0 && snap.rssi <= NO_RSSI) return null

        if (fromManager) used.add("manager")
        if (fromTransport) used.add("transport")
        if (snap.matched) used.add("scan")
        snap.sources = used.joinToString("+")
        return snap
    }

    @SuppressLint("MissingPermission")
    private fun sampleOnce() {
        tick++
        if (tick % SCAN_EVERY == 0) {
            runCatching { wifiManager.startScan() }
            refreshScans()
        }

        val snap = collect()
        if (snap == null) {
            ssidView.text = "Not connected"
            subView.text = "No Wi-Fi transport available"
            diagView.text = ""
            chipRow.removeAllViews()
            dial.valid = false
            bucketBar.valid = false
            rssiReadout.text = "—"
            overlapBar.score = -1
            overlapCaption.text = "no Wi-Fi link"
            return
        }

        val freq = snap.frequency
        val chan = freqToChannel(freq)
        val bandName = when (bandOf(freq)) {
            0 -> "2.4 GHz"; 1 -> "5 GHz"; 2 -> "6 GHz"; else -> "unknown band"
        }

        ssidView.text = snap.ssid ?: "(SSID redacted)"
        val widthTxt = if (snap.channelWidth >= 0) widthLabel(snap.channelWidth) else "—"
        subView.text = "${snap.bssid ?: "—"}  ·  $bandName  ·  ch $chan  ·  $widthTxt"

        chipRow.removeAllViews()
        chipRow.addView(chip(generationLabel(snap), OK))
        chipRow.addView(chip(phyLettersLabel(snap), ACCENT))
        snap.capabilities?.let { caps ->
            securityLabel(caps)?.let { chipRow.addView(chip(it, VIOLET)) }
        }
        if (snap.mloLinks > 0) chipRow.addView(chip("MLO ${snap.mloLinks}", AMBER))

        diagView.text = buildString {
            append("src=")
            append(if (snap.sources.isEmpty()) "none" else snap.sources)
            append("  scan=")
            append(scanResults.size)
            append("  match=")
            append(if (snap.matched) "yes" else "no")
            if (!hasLocationPermission()) append("  loc=DENIED")
            if (!snap.hasSignal) append("  no-rssi")
            if (!snap.hasSpeed) append("  no-speed")
        }

        val speed = snap.speedMbps
        dial.valid = snap.hasSpeed
        dial.ceilingMbps = snap.ceilingMbps

        if (snap.hasSpeed) {
            var isDrop = false
            if (lastSpeed > 0 && speed < lastSpeed - maxOf(8, (lastSpeed * 0.20f).toInt())) {
                isDrop = true
            }
            lastSpeed = speed

            val now = System.currentTimeMillis()
            samples.add(Sample(now, speed, isDrop))
            samples.removeAll { now - it.t > WINDOW_MS }

            val drops = samples.count { it.drop }
            val peak = samples.maxOfOrNull { it.mbps } ?: speed
            val scale = (maxOf(150, (peak * 1.25f).roundToInt()) / 50 + 1) * 50

            dial.maxSpeed = scale
            dial.speedMbps = speed

            val ceilTxt = if (snap.ceilingMbps > 0) "  ·  max ${snap.ceilingMbps}" else ""
            dropView.text = "$drops drop${if (drops == 1) "" else "s"} / 60 s" +
                    "  ·  peak $peak Mbps$ceilTxt"
            dropView.setTextColor(if (drops == 0) OK else if (drops < 3) AMBER else WARN)
            history.update(samples, scale, now)
        } else {
            dropView.text = "link speed not reported"
            dropView.setTextColor(MUTED)
            history.update(emptyList(), 150, System.currentTimeMillis())
        }

        bucketBar.valid = snap.hasSignal
        bucketBar.rssi = snap.rssi
        if (snap.hasSignal) {
            val level = WifiManager.calculateSignalLevel(snap.rssi, 5)
            rssiReadout.text = "${snap.rssi} dBm  ·  ${bucketBar.labelFor(snap.rssi)}  ·  bars $level/4"
        } else {
            rssiReadout.text = "signal not reported"
        }

        val myWidth = if (snap.channelWidth >= 0) widthMhz(snap.channelWidth) else 20
        val score = if (freq > 0) overlapScore(freq, myWidth, snap.bssid, scanResults) else -1
        overlapBar.score = score

        overlapCaption.text = when {
            score < 0 && scanResults.isEmpty() -> "no scans — grant location permission"
            score < 0 -> "no link frequency available"
            overlapCount == 0 -> "no APs share your ${myWidth} MHz window"
            else -> buildString {
                append(overlapCount)
                append(if (overlapCount == 1) " AP overlaps " else " APs overlap ")
                append("your ${myWidth} MHz window")
                if (coChannelCount > 0) {
                    append("  ·  ")
                    append(coChannelCount)
                    append(" co-channel")
                }
                append("  —  ")
                append(
                    when {
                        score >= 80 -> "low pressure"
                        score >= 55 -> "moderate"
                        score >= 30 -> "crowded"
                        else -> "saturated"
                    }
                )
            }
        }
    }

    /* --------------------------- wifi helpers -------------------------- */

    private fun generationLabel(snap: LinkSnapshot): String = when (snap.standard) {
        STD_LEGACY -> "Legacy 802.11 a/b/g"
        STD_11N    -> "Wi-Fi 4 (802.11n)"
        STD_11AC   -> "Wi-Fi 5 (802.11ac)"
        STD_11AX   -> if (snap.frequency > 5925) "Wi-Fi 6E (802.11ax)"
                      else "Wi-Fi 6 (802.11ax)"
        STD_11AD   -> "WiGig (802.11ad)"
        STD_11BE   -> "Wi-Fi 7 (802.11be)"
        STD_11AZ   -> "802.11az"
        else -> when (bandOf(snap.frequency)) {
            0 -> "Wi-Fi legacy (2.4 GHz)"
            1 -> "Wi-Fi legacy (5 GHz)"
            2 -> "Wi-Fi 6E (6 GHz)"
            else -> "unknown standard"
        }
    }

    private fun phyLettersLabel(snap: LinkSnapshot): String {
        val std = snap.standard
        val sb = StringBuilder()
        when (bandOf(snap.frequency)) {
            0 -> {
                sb.append("b/g")
                if (std >= STD_11N) sb.append("/n")
                if (std >= STD_11AX) sb.append("/ax")
                if (std >= STD_11BE) sb.append("/be")
            }
            1 -> {
                sb.append("a/n")
                if (std >= STD_11AC) sb.append("/ac")
                if (std >= STD_11AX) sb.append("/ax")
                if (std >= STD_11BE) sb.append("/be")
            }
            2 -> {
                sb.append("ax")
                if (std >= STD_11BE) sb.append("/be")
            }
            else -> return "802.11 —"
        }
        return "802.11 " + sb.toString()
    }

    private fun securityLabel(caps: String): String? = when {
        caps.contains("WPA3") -> "WPA3"
        caps.contains("WPA2") -> "WPA2"
        caps.contains("WPA")  -> "WPA"
        caps.contains("WEP")  -> "WEP"
        else -> null
    }

    private fun widthLabel(w: Int) = when (w) {
        0 -> "20 MHz"; 1 -> "40 MHz"; 2 -> "80 MHz"
        3 -> "160 MHz"; 4 -> "80+80 MHz"; 5 -> "320 MHz"; else -> "—"
    }

    private fun bandOf(f: Int) = when {
        f in 2400..2500 -> 0
        f in 5150..5895 -> 1
        f in 5925..7125 -> 2
        else -> -1
    }

    private fun freqToChannel(f: Int): Int = when {
        f == 2484 -> 14
        f in 2412..2472 -> (f - 2412) / 5 + 1
        f in 5160..5885 -> (f - 5000) / 5
        f in 5955..7115 -> (f - 5950) / 5
        else -> 0
    }

    @SuppressLint("MissingPermission")
    private fun overlapScore(
        myFreq: Int,
        myWidthMhz: Int,
        myBssid: String?,
        results: List<ScanResult>
    ): Int {
        overlapCount = 0
        coChannelCount = 0
        if (myFreq <= 0) return -1
        if (results.isEmpty()) return -1

        val myW = myWidthMhz.coerceAtLeast(20)
        val myLo = myFreq - myW / 2.0
        val myHi = myFreq + myW / 2.0

        var penalty = 0.0
        results.forEach { r ->
            if (r.frequency <= 0) return@forEach
            if (myBssid != null && r.BSSID == myBssid) return@forEach

            val rW = widthMhz(r.channelWidth)
            val rLo = r.frequency - rW / 2.0
            val rHi = r.frequency + rW / 2.0
            val inter = min(myHi, rHi) - max(myLo, rLo)
            if (inter <= 0.0) return@forEach

            val frac = (inter / myW).coerceIn(0.0, 1.0)
            val loud = ((r.level + 92).coerceIn(0, 62)) / 62.0
            penalty += frac * (0.15 + 0.85 * loud)
            overlapCount++
            if (r.frequency == myFreq) coChannelCount++
        }

        if (overlapCount == 0) return 100
        return (100.0 * exp(-penalty * 0.42)).roundToInt().coerceIn(0, 100)
    }
}

/* ------------------------------------------------------------------ */
/*  SpeedDialView — long floating pointer, clear centre               */
/* ------------------------------------------------------------------ */

class SpeedDialView @JvmOverloads constructor(
    ctx: Context, attrs: AttributeSet? = null
) : View(ctx, attrs) {

    var speedMbps: Int = 0
        set(v) { field = v.coerceAtLeast(0); invalidate() }

    var maxSpeed: Int = 150
        set(v) { field = v.coerceAtLeast(10); invalidate() }

    var ceilingMbps: Int = 0
        set(v) { field = v.coerceAtLeast(0); invalidate() }

    var valid: Boolean = true
        set(v) { field = v; invalidate() }

    private val startAngle = 135f
    private val sweep = 270f
    private val segments = 90

    private val ring = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.STROKE; strokeCap = Paint.Cap.BUTT
    }
    private val tickP = Paint(Paint.ANTI_ALIAS_FLAG)
    private val ceilP = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.STROKE; strokeWidth = dpx(2f)
        strokeCap = Paint.Cap.ROUND; color = Color.WHITE
    }
    private val pointer = Paint(Paint.ANTI_ALIAS_FLAG).apply { style = Paint.Style.FILL }
    private val textP = Paint(Paint.ANTI_ALIAS_FLAG).apply { textAlign = Paint.Align.CENTER }
    private val path = Path()
    private val rect = RectF()

    override fun onMeasure(widthMeasureSpec: Int, heightMeasureSpec: Int) {
        setMeasuredDimension(MeasureSpec.getSize(widthMeasureSpec), dpx(230f).toInt())
    }

    override fun onDraw(canvas: Canvas) {
        val cx = width / 2f
        val cy = height / 2f + dpx(2f)
        val stroke = dpx(15f)
        val r = min(width.toFloat(), height.toFloat()) / 2f - dpx(26f)
        if (r <= dpx(20f)) return
        rect.set(cx - r, cy - r, cx + r, cy + r)

        ring.strokeWidth = stroke
        ring.color = TRACK
        canvas.drawArc(rect, startAngle, sweep, false, ring)

        val t = if (valid && maxSpeed > 0) {
            (speedMbps.toFloat() / maxSpeed).coerceIn(0f, 1f)
        } else 0f
        if (valid) {
            val segSweep = sweep / segments
            for (i in 0 until segments) {
                val frac = i / (segments - 1f)
                if (frac > t) break
                ring.color = qualityColor(frac)
                canvas.drawArc(rect, startAngle + i * segSweep, segSweep + 1.2f, false, ring)
            }
        }

        tickP.strokeWidth = dpx(1.6f)
        tickP.color = 0xFF33404F.toInt()
        for (i in 0..10) {
            val a = Math.toRadians((startAngle + sweep * (i / 10f)).toDouble())
            val outer = r - stroke / 2f - dpx(3f)
            val inner = outer - dpx(7f)
            canvas.drawLine(
                cx + cos(a).toFloat() * inner, cy + sin(a).toFloat() * inner,
                cx + cos(a).toFloat() * outer, cy + sin(a).toFloat() * outer, tickP
            )
        }

        if (valid && ceilingMbps in 1..maxSpeed) {
            val ca = Math.toRadians(
                (startAngle + sweep * (ceilingMbps.toFloat() / maxSpeed)).toDouble()
            )
            val i0 = r - stroke / 2f - dpx(2f)
            val o0 = r + stroke / 2f + dpx(2f)
            canvas.drawLine(
                cx + cos(ca).toFloat() * i0, cy + sin(ca).toFloat() * i0,
                cx + cos(ca).toFloat() * o0, cy + sin(ca).toFloat() * o0, ceilP
            )
        }

        if (valid) {
            val ang = Math.toRadians((startAngle + sweep * t).toDouble())
            val ux = cos(ang).toFloat()
            val uy = sin(ang).toFloat()
            val px = -uy
            val py = ux
            val baseR = r * 0.58f
            val apexR = r + dpx(3f)
            val halfW = dpx(6f)
            path.reset()
            path.moveTo(cx + ux * apexR, cy + uy * apexR)
            path.lineTo(cx + ux * baseR + px * halfW, cy + uy * baseR + py * halfW)
            path.lineTo(cx + ux * baseR - px * halfW, cy + uy * baseR - py * halfW)
            path.close()
            pointer.color = qualityColor(t)
            canvas.drawPath(path, pointer)
            canvas.drawCircle(cx + ux * apexR, cy + uy * apexR, dpx(3f), pointer)
        }

        textP.color = if (valid) qualityColor(t) else MUTED
        textP.textSize = dpx(32f)
        textP.typeface = android.graphics.Typeface.create(
            android.graphics.Typeface.DEFAULT, android.graphics.Typeface.BOLD
        )
        canvas.drawText(if (valid) speedMbps.toString() else "--", cx, cy + dpx(11f), textP)

        textP.typeface = android.graphics.Typeface.DEFAULT
        textP.textSize = dpx(10f)
        textP.color = MUTED
        canvas.drawText(if (valid) "Mbps" else "not reported", cx, cy + dpx(28f), textP)

        textP.textSize = dpx(9.5f)
        textP.color = MUTED
        val lr = r + stroke / 2f + dpx(11f)
        val a0 = Math.toRadians(startAngle.toDouble())
        val a1 = Math.toRadians((startAngle + sweep).toDouble())
        canvas.drawText(
            "0", cx + cos(a0).toFloat() * lr, cy + sin(a0).toFloat() * lr + dpx(3f), textP
        )
        canvas.drawText(
            "$maxSpeed", cx + cos(a1).toFloat() * lr, cy + sin(a1).toFloat() * lr + dpx(3f), textP
        )
    }
}

/* ------------------------------------------------------------------ */
/*  SpeedHistoryView                                                  */
/* ------------------------------------------------------------------ */

class SpeedHistoryView @JvmOverloads constructor(
    ctx: Context, attrs: AttributeSet? = null
) : View(ctx, attrs) {

    private var data: List<Sample> = emptyList()
    private var now = 0L
    private var scale = 150

    private val line = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.STROKE; strokeWidth = dpx(2f)
    }
    private val bgp = Paint(Paint.ANTI_ALIAS_FLAG)
    private val dot = Paint(Paint.ANTI_ALIAS_FLAG)
    private val grid = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        strokeWidth = dpx(1f); color = 0xFF1E2733.toInt()
    }
    private val txt = Paint(Paint.ANTI_ALIAS_FLAG).apply { textSize = dpx(8.5f); color = MUTED }

    fun update(list: List<Sample>, scaleMbps: Int, nowMs: Long) {
        data = list.toList(); scale = scaleMbps; now = nowMs; invalidate()
    }

    override fun onMeasure(widthMeasureSpec: Int, heightMeasureSpec: Int) {
        setMeasuredDimension(MeasureSpec.getSize(widthMeasureSpec), dpx(72f).toInt())
    }

    override fun onDraw(canvas: Canvas) {
        val pad = dpx(4f)
        val left = pad
        val right = width - pad
        val top = pad
        val bottom = height - dpx(13f)
        val h = bottom - top
        if (h <= 0 || right <= left) return

        bgp.color = 0xFF10161D.toInt()
        canvas.drawRoundRect(
            RectF(0f, 0f, width.toFloat(), height.toFloat()), dpx(10f), dpx(10f), bgp
        )

        for (i in 0..2) {
            val y = top + h * (i / 2f)
            canvas.drawLine(left, y, right, y, grid)
        }

        val winStart = now - 60_000L
        val path = Path()
        var started = false
        data.forEach { s ->
            val x = left + ((s.t - winStart).toFloat() / 60_000f).coerceIn(0f, 1f) * (right - left)
            val y = bottom - (s.mbps.toFloat() / scale).coerceIn(0f, 1f) * h
            if (!started) { path.moveTo(x, y); started = true } else path.lineTo(x, y)
        }
        line.color = 0xFF4FA3FF.toInt()
        if (started) canvas.drawPath(path, line)

        dot.color = WARN
        data.forEach { s ->
            if (!s.drop) return@forEach
            val x = left + ((s.t - winStart).toFloat() / 60_000f).coerceIn(0f, 1f) * (right - left)
            val y = bottom - (s.mbps.toFloat() / scale).coerceIn(0f, 1f) * h
            canvas.drawCircle(x, y, dpx(3f), dot)
        }

        txt.color = MUTED
        canvas.drawText("60 s", left, height - dpx(3f), txt)
        txt.textAlign = Paint.Align.RIGHT
        canvas.drawText("now  ·  0-$scale Mbps", right, height - dpx(3f), txt)
        txt.textAlign = Paint.Align.LEFT
    }
}

/* ------------------------------------------------------------------ */
/*  SignalBucketBar                                                   */
/* ------------------------------------------------------------------ */

class SignalBucketBar @JvmOverloads constructor(
    ctx: Context, attrs: AttributeSet? = null
) : View(ctx, attrs) {

    private val edges = intArrayOf(-50, -60, -70, -80, -90)
    private val names = arrayOf("Excellent", "Good", "Fair", "Weak", "Poor")

    var rssi: Int = NO_RSSI
        set(v) { field = v; invalidate() }

    var valid: Boolean = true
        set(v) { field = v; invalidate() }

    private val fillP = Paint(Paint.ANTI_ALIAS_FLAG)
    private val strokeP = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.STROKE; strokeWidth = dpx(2f); color = Color.WHITE
    }
    private val txt = Paint(Paint.ANTI_ALIAS_FLAG).apply { textAlign = Paint.Align.CENTER }
    private val markerP = Paint(Paint.ANTI_ALIAS_FLAG).apply { color = TXT }
    private val marker = Path()

    fun labelFor(r: Int): String {
        for (i in edges.indices) if (r >= edges[i]) return names[i]
        return names.last()
    }

    private fun bucketIndex(r: Int): Int {
        for (i in edges.indices) if (r >= edges[i]) return i
        return edges.size - 1
    }

    override fun onMeasure(widthMeasureSpec: Int, heightMeasureSpec: Int) {
        setMeasuredDimension(MeasureSpec.getSize(widthMeasureSpec), dpx(92f).toInt())
    }

    override fun onDraw(canvas: Canvas) {
        val pad = dpx(3f)
        val barTop = dpx(18f)
        val barH = dpx(28f)
        val n = edges.size
        val gap = dpx(4f)
        val segW = (width - pad * 2 - gap * (n - 1)) / n
        val active = if (valid) bucketIndex(rssi) else -1

        for (i in 0 until n) {
            val l = pad + i * (segW + gap)
            val r = l + segW
            val col = qualityColor(1f - i / (n - 1f))
            val rect = RectF(l, barTop, r, barTop + barH)

            fillP.color = col
            fillP.alpha = when {
                active < 0 -> 70
                i == active -> 255
                else -> 62
            }
            canvas.drawRoundRect(rect, dpx(6f), dpx(6f), fillP)

            if (i == active) canvas.drawRoundRect(rect, dpx(6f), dpx(6f), strokeP)

            txt.textSize = dpx(9.5f)
            txt.color = if (i == active) TXT else MUTED
            txt.typeface = if (i == active)
                android.graphics.Typeface.create(
                    android.graphics.Typeface.DEFAULT, android.graphics.Typeface.BOLD
                )
            else android.graphics.Typeface.DEFAULT
            canvas.drawText(names[i], (l + r) / 2f, barTop + barH + dpx(13f), txt)

            txt.typeface = android.graphics.Typeface.DEFAULT
            txt.textSize = dpx(8.5f)
            txt.color = MUTED
            val edgeLabel = when (i) {
                0 -> ">= ${edges[0]}"
                n - 1 -> "< ${edges[i]}"
                else -> "${edges[i]}..${edges[i - 1]}"
            }
            canvas.drawText(edgeLabel, (l + r) / 2f, barTop + barH + dpx(25f), txt)
        }

        if (active >= 0) {
            val upper = edges[active]
            val lower = if (active == n - 1) -100 else edges[active + 1]
            val frac = ((rssi - lower).toFloat() / (upper - lower)).coerceIn(0f, 1f)
            val l = pad + active * (segW + gap)
            val x = l + frac * segW
            marker.reset()
            marker.moveTo(x, barTop - dpx(2f))
            marker.lineTo(x - dpx(5f), barTop - dpx(11f))
            marker.lineTo(x + dpx(5f), barTop - dpx(11f))
            marker.close()
            canvas.drawPath(marker, markerP)
        }
    }
}

/* ------------------------------------------------------------------ */
/*  ScoreBar                                                          */
/* ------------------------------------------------------------------ */

class ScoreBar @JvmOverloads constructor(
    ctx: Context, attrs: AttributeSet? = null
) : View(ctx, attrs) {

    var score: Int = -1
        set(v) { field = v; invalidate() }

    private val track = Paint(Paint.ANTI_ALIAS_FLAG)
    private val fillP = Paint(Paint.ANTI_ALIAS_FLAG)
    private val txt = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        textSize = dpx(13f)
        textAlign = Paint.Align.RIGHT
        typeface = android.graphics.Typeface.create(
            android.graphics.Typeface.DEFAULT, android.graphics.Typeface.BOLD
        )
    }

    override fun onMeasure(widthMeasureSpec: Int, heightMeasureSpec: Int) {
        setMeasuredDimension(MeasureSpec.getSize(widthMeasureSpec), dpx(50f).toInt())
    }

    override fun onDraw(canvas: Canvas) {
        val pad = dpx(2f)
        val barH = dpx(26f)
        val top = dpx(5f)
        val rect = RectF(pad, top, width - pad, top + barH)

        track.color = TRACK
        canvas.drawRoundRect(rect, dpx(13f), dpx(13f), track)

        if (score >= 0) {
            val t = score / 100f
            val fr = RectF(pad, top, pad + (width - pad * 2) * t, top + barH)
            fillP.color = qualityColor(t)
            canvas.drawRoundRect(fr, dpx(13f), dpx(13f), fillP)

            txt.color = qualityColor(t)
            canvas.drawText("$score", width - pad - dpx(8f), top + barH - dpx(7f), txt)
        } else {
            txt.color = MUTED
            txt.textSize = dpx(11f)
            canvas.drawText("n/a", width - pad - dpx(8f), top + barH - dpx(8f), txt)
            txt.textSize = dpx(13f)
        }
    }
}