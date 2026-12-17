/*
 * Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Christian Reitwiessner
 */

const packed = document.getElementById("docgen-packed-main");
const SCROLL_KEY = "docgenScrollY";
const RELOAD_KEY = `docgen-scroll:${location.pathname}${location.search}`;

/**
 * The reader's position when the browser returns to this page, or `undefined` when following a
 * link to it. A reload can ignore history changes made while the page unloads, but keeps
 * session storage, so a reload reads the position from there.
 */
function savedPosition() {
  const type = performance.getEntriesByType("navigation")[0]?.type;
  try {
    if (type === "reload") {
      const stored = sessionStorage.getItem(RELOAD_KEY);
      if (stored !== null) return Number(stored);
    } else {
      // A position from an earlier visit must not apply to a reload of this one.
      sessionStorage.removeItem(RELOAD_KEY);
    }
  } catch {
    // Storage can be unavailable, for example when the reader blocks it.
  }
  if (type === "reload" || type === "back_forward") return history.state?.[SCROLL_KEY] ?? null;
  return undefined;
}

/**
 * Record the reader's position from now on. Called once the declarations are in place, so that
 * leaving the page while it is still loading keeps the position recorded on an earlier visit.
 */
function rememberPosition() {
  const remember = () => {
    history.replaceState({ ...history.state, [SCROLL_KEY]: scrollY }, "");
  };
  let timer;
  addEventListener("scroll", () => {
    clearTimeout(timer);
    timer = setTimeout(remember, 200);
  }, { passive: true });
  addEventListener("pagehide", () => {
    remember();
    try {
      sessionStorage.setItem(RELOAD_KEY, String(scrollY));
    } catch {
      // Without storage, a reload falls back to the position recorded while scrolling.
    }
  });
}

if (packed) {
  // The page is too short for the browser to restore its position before the declarations
  // arrive, so the position is recorded and restored here.
  const saved = savedPosition();

  const status = packed.querySelector('[role="status"]');
  status.textContent = "Loading declarations…";
  try {
    const encoded = packed.querySelector("script").textContent;
    // Fetching a data URL decodes the base64 natively, which is much faster than `atob`.
    const response = await fetch(`data:application/gzip;base64,${encoded}`);
    const stream = response.body.pipeThrough(new DecompressionStream("gzip"));
    // The publishing workflow encodes this same-origin HTML after building the API pages.
    const declarations = document.createElement("template");
    declarations.innerHTML = await new Response(stream).text();
    packed.replaceWith(declarations.content);

    if (saved !== undefined) {
      // Without a recorded position, leave the restoration to the browser.
      if (Number.isFinite(saved)) scrollTo(0, saved);
    } else {
      // The browser may have tried to resolve the fragment before its declaration was inserted.
      const fragment = location.hash.slice(1);
      let id = fragment;
      try {
        id = decodeURIComponent(fragment);
      } catch {
        // A literal percent in an anchor need not form a URL escape.
      }
      if (id) (document.getElementById(id) ?? document.getElementById(fragment))?.scrollIntoView();
    }
    rememberPosition();
  } catch (error) {
    status.textContent = "Could not load declarations. The Lean source is linked in the sidebar.";
    console.error(error);
  }
}
