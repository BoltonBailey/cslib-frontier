// CS Domain Maps: shared shell, theme sync (`localStorage("viz-theme")`), hash state, and links.
// Zero external dependencies; every page embeds its payload in `<script id="data">`.
"use strict";

const M = (() => {
  // Apply saved theme immediately to avoid a flash before first paint.
  try {
    const saved = localStorage.getItem("viz-theme");
    if (saved === "light" || saved === "dark") document.documentElement.dataset.theme = saved;
  } catch (_e) { /* storage may be unavailable */ }

  const data = JSON.parse(document.getElementById("data").textContent);
  const meta = data.meta;

  const PALETTE = [
    "var(--s1)", "var(--s2)", "var(--s3)", "var(--s4)",
    "var(--s5)", "var(--s6)", "var(--s7)", "var(--s8)",
  ];
  const colorAt = (i) => PALETTE[((i % PALETTE.length) + PALETTE.length) % PALETTE.length];

  const has = (obj, k) => obj != null && Object.hasOwn(obj, k);
  const safeHttpUrl = (u) => typeof u === "string" && /^https?:\/\//i.test(u);
  const int = (v) => Math.round(v || 0).toLocaleString("en-US");
  const esc = (s) => String(s == null ? "" : s).replace(/[&<>"']/g, (c) =>
    ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const inlineCode = (s) => esc(s).replace(/`([^`\n]+)`/g, "<code>$1</code>");
  const when = (t) => t
    ? new Date(t * 1000).toLocaleString("en-US",
        { year: "numeric", month: "short", day: "numeric", hour: "2-digit", minute: "2-digit", timeZone: "UTC" }) + " UTC"
    : "local checkout";

  // Commit-pinned source & GitHub issue links.
  const source = (path, line) =>
    `${meta.repoUrl}/blob/${meta.sha}/${path}${line ? "#L" + line : ""}`;
  const tree = (path) => `${meta.repoUrl}/tree/${meta.sha}/${path}`;
  const issue = (n) => `${meta.repoUrl}/issues/${n}`;
  const resultHref = (id) => `../viz/results.html#id=${encodeURIComponent(id)}`;

  function tiles(el, items) {
    if (!el) return;
    el.innerHTML = items.map(([label, value, note]) =>
      `<div class="card tile"><span class="label">${esc(label)}</span>` +
      `<span class="value">${esc(typeof value === "number" ? int(value) : value)}</span>` +
      (note ? `<span class="note">${esc(note)}</span>` : "") +
      `</div>`
    ).join("");
  }

  function pill(text, kind = "", dotColor = "") {
    const dot = dotColor ? `<span class="dot" style="background:${dotColor}"></span>` : "";
    return `<span class="pill${kind ? " " + kind : ""}">${dot}${esc(text)}</span>`;
  }

  // Shared top bar with links to site home, guide, registered results, complexity zoo & all 7 map pages.
  function header(active) {
    const mapPages = [
      ["index.html", "Overview"],
      ["reductions.html", "Reductions"],
      ["crypto.html", "Crypto"],
      ["algorithms.html", "Algorithms"],
      ["models.html", "Models"],
      ["blueprints.html", "Blueprints"],
      ["errata.html", "Errata"],
    ];
    const siteLinks = [
      ["../", "Home"],
      ["../guide/", "Guide"],
      ["../viz/results.html", "Results"],
      ["../class-inclusions/", "Zoo"],
    ];
    const h = document.createElement("header");
    h.className = "top";
    h.innerHTML =
      `<div class="bar"><a class="brand" href="index.html">cslib-frontier · maps</a><nav aria-label="Domain maps">` +
      mapPages.map(([href, lbl]) =>
        `<a href="${href}"${lbl === active ? ' aria-current="page"' : ""}>${lbl}</a>`
      ).join("") +
      `<span class="nav-sep" aria-hidden="true"></span>` +
      siteLinks.map(([href, lbl]) =>
        `<a class="ext-link" href="${href}">${lbl}</a>`
      ).join("") +
      `</nav><button class="theme-toggle" type="button" aria-label="Toggle light or dark theme">◐ Theme</button></div>`;
    const topbar = document.getElementById("csf-topbar");
    if (topbar) topbar.after(h);
    else document.body.prepend(h);

    h.querySelector(".theme-toggle").addEventListener("click", () => {
      const dark = getComputedStyle(document.documentElement).colorScheme.includes("dark");
      const next = dark ? "light" : "dark";
      document.documentElement.dataset.theme = next;
      try { localStorage.setItem("viz-theme", next); } catch (_e) { /* ignore */ }
      document.dispatchEvent(new Event("themechange"));
    });

    const f = document.createElement("footer");
    f.className = "page";
    const shortSha = meta.sha.slice(0, 12);
    f.innerHTML =
      `Generated from <a href="${esc(meta.repoUrl)}/commit/${esc(meta.sha)}"><code>${esc(shortSha)}</code></a> ` +
      `(${esc(when(meta.time))}) by <code>tools/maps/build.py</code>. ` +
      (meta.hasIndex
        ? "Declaration anchors verified against the doc-gen4 declaration index."
        : "Built directly from repository sources; declaration links resolve to module API pages and commit-pinned source lines.");
    document.body.appendChild(f);
  }

  // URL hash state persistence.
  function getHash() {
    const out = {};
    location.hash.slice(1).split("&").filter(Boolean).forEach((kv) => {
      const i = kv.indexOf("=");
      const k = i < 0 ? kv : kv.slice(0, i);
      const v = i < 0 ? "" : kv.slice(i + 1);
      try {
        out[decodeURIComponent(k)] = decodeURIComponent(v);
      } catch (_e) { /* ignore malformed encoding */ }
    });
    return out;
  }

  function setHash(obj) {
    const s = Object.entries(obj)
      .filter(([, v]) => v !== "" && v != null && v !== false)
      .map(([k, v]) => `${encodeURIComponent(k)}=${encodeURIComponent(v)}`)
      .join("&");
    history.replaceState(null, "", s ? "#" + s : location.pathname + location.search);
  }

  // Floating tooltip for `[data-tip]` elements.
  const tip = document.createElement("div");
  tip.className = "tip";
  tip.setAttribute("role", "status");
  document.body.appendChild(tip);
  function showTip(htmlText, x, y) {
    tip.innerHTML = htmlText;
    tip.style.display = "block";
    const w = tip.offsetWidth, h = tip.offsetHeight;
    let left = x + 14, top = y + 14;
    const barEl = document.getElementById("csf-topbar");
    const minTop = (barEl ? barEl.offsetHeight : 0) + 8;
    if (left + w > window.innerWidth - 8) left = x - w - 14;
    if (top + h > window.innerHeight - 8) top = y - h - 14;
    tip.style.left = Math.max(8, left) + "px";
    tip.style.top = Math.max(minTop, top) + "px";
  }
  const hideTip = () => { tip.style.display = "none"; };
  document.addEventListener("mousemove", (ev) => {
    const t = ev.target.closest && ev.target.closest("[data-tip]");
    if (t) showTip(esc(t.dataset.tip), ev.clientX, ev.clientY);
    else hideTip();
  });

  return {
    data, meta, colorAt, has, safeHttpUrl, int, esc, inlineCode, when, source, tree, issue, resultHref,
    tiles, pill, header, getHash, setHash, showTip, hideTip,
  };
})();
