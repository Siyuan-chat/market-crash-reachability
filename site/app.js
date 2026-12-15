"use strict";
(() => {
  const $ = s => document.querySelector(s);
  const video = $("video");
  const initial = { video: $("video source").getAttribute("src"), poster: video.getAttribute("poster"),
    track: $("video track").getAttribute("src"), title: video.getAttribute("aria-label"), length:200 };
  function trackUrl(path) {
    if (location.protocol !== "file:") return path;
    const data = JSON.parse($("#offline-captions").textContent);
    return "data:text/vtt;charset=utf-8," + encodeURIComponent(data[path.split("?")[0]]);
  }
  if (location.protocol === "file:") $("video track").src = trackUrl(initial.track);
  const player = $("#player");
  const study = $("#study");
  const landing = $("#landing");
  player.append($("#film"));
  let currentURL;
  const cards = [...document.querySelectorAll("a[data-episode]")];
  const options = new Map(cards.map(el => [el.dataset.episode, el.dataset]));
  // Old overview links in the repository and in saved reading pages.
  const legacyTimes = new Map([[5,16],[21,43],[41,43],[48,70],[64,91],[79,102],
    [104,136],[113,160],[129,169],[140,160],[143,63],[154,174],[160,174],[178,196]]);
  const chapters = [...document.querySelectorAll("[data-time]")];
  let active = null, pending, generation = 0;
  const choose = id => options.has(id) ? id : null;
  function markChapter() {
    if (active !== null) return;
    const selected = chapters.filter(b => Number(b.dataset.time) <= video.currentTime + .01).pop();
    chapters.forEach(b => {
      if (b === selected) b.setAttribute("aria-current", "time");
      else b.removeAttribute("aria-current");
    });
  }
  function validTime(raw, duration) {
    const n = Number(raw);
    return /^\d+(\.\d+)?$/.test(raw || "") && n >= 0 && n < Number(duration) ? n : 0;
  }
  function urlFor(id, t = 0) {
    const u = new URL(location.href);
    u.search = "";
    if (id !== null) {
      u.searchParams.set("episode",id);
      if (t > 0) u.searchParams.set("at",t);
      u.hash = "series";
    } else {
      u.searchParams.set("t",t);
      if (t === 140 || t === 160) u.searchParams.set("cut", "200");
      u.hash = "film";
    }
    return u;
  }
  // The native CC menu remains usable in full screen. Inline text keeps the axes clear.
  const box = $("#caption-box");
  const cc = $("#below");
  function showCaption() {
    const track = video.textTracks[0];
    box.textContent = Array.from(track?.activeCues || [], cue => cue.text).join("\n");
  }
  function below(enabled) {
    const track = video.textTracks[0];
    box.hidden = !enabled;
    cc.setAttribute("aria-pressed", String(enabled));
    if (track) {
      track.oncuechange = enabled ? showCaption : null;
      track.mode = enabled ? "hidden" : "disabled";
    }
    showCaption();
  }
  let preferBelow = innerWidth <= 620;
  cc.onclick = () => { preferBelow = box.hidden; below(preferBelow); };
  video.textTracks.onchange = () => {
    const track = video.textTracks[0];
    if (!box.hidden && track && track.mode !== "hidden") {
      preferBelow = false;
      box.hidden = true;
      cc.setAttribute("aria-pressed","false");
      track.oncuechange = null;
    }
  };
  function select(id, sec, play) {
    const metadata = options.get(id) || initial;
    const token = ++generation;
    const showFilm = id === null;
    const changed = active !== id;
    const selected = cards.findIndex(c => c.dataset.episode === id);
    video.pause();
    if (pending) video.removeEventListener("loadedmetadata",pending);
    $("#media-status").hidden = true;
    $("#copy-feedback").textContent = "";
    active = id;
    $(".chapters").hidden = $("#original-links").hidden = !showFilm;
    $("#switches").hidden = showFilm;
    $("#prev").disabled = selected <= 0;
    $("#next").disabled = selected >= cards.length - 1;
    $("#permalink").href = urlFor(id);
    $("#screen-title").textContent = metadata.title;
    cards.forEach(card => {
      const current = id === card.dataset.episode;
      $("#notes-"+card.dataset.episode).hidden = !current;
      $("#key-"+card.dataset.episode).hidden = !current;
      if (current) card.setAttribute("aria-current","true");
      else card.removeAttribute("aria-current");
    });
    if (changed) {
      const keepCaptions = !showFilm && preferBelow;
      below(false);
      const sub = document.createElement("track");
      sub.kind = "captions";
      sub.srclang = "en";
      sub.label = "English";
      sub.src = trackUrl(metadata.track);
      video.preload = sec > 0 ? 'metadata' : 'none';
      video.replaceChildren(sub);
      video.setAttribute("aria-label",metadata.title);
      video.poster = metadata.poster;
      video.src = metadata.video;
      video.load();
      if (keepCaptions) below(true);
    }
    pending = () => {
      if (generation !== token) return;
      if (sec || video.currentTime > 0) video.currentTime = sec;
      markChapter();
    };
    if (video.readyState >= 1) pending();
    else {
      if (sec > 0) video.preload = "metadata";
      video.addEventListener("loadedmetadata",pending,{once:true});
    }
    if (play) video.play().catch(() => {
      if (token === generation) video.focus({preventScroll:true});
    });
    markChapter();
  }
  function showPlayer(id, sec, play) {
    if (!player.open) player.showModal();
    select(id, sec, play);
    player.scrollTop = 0;
    if (!play) video.focus({preventScroll:true});
  }
  function visit(id, sec=0, play=false) {
    const u = urlFor(id, sec);
    if (u.href !== location.href) {
      // Carry the original reading position across chapter and episode changes.
      const back = player.open ? history.state?.back : {url:location.href, y:scrollY};
      history.pushState({back}, "", u);
    }
    currentURL = location.href;
    showPlayer(id, sec, play);
  }
  function dismiss() {
    video.pause();
    if (player.open) player.close();
  }
  function closePlayer() {
    const back = history.state?.back;
    const fallback = new URL(active === null ? "#main" : "#episodes", location.href);
    fallback.search = "";
    history.replaceState(null, "", back?.url || fallback);
    restore();
    if (back) window.scrollTo(0, back.y);
  }
  $("#close").onclick = closePlayer;
  player.addEventListener("cancel", e => { e.preventDefault(); closePlayer(); });
  player.addEventListener("click", e => {
    if (e.target === player) closePlayer();
  });

  function reveal(hash, scroll) {
    const target = document.getElementById(hash.slice(1));
    const section = target?.closest("#study > section, #study > footer");
    landing.hidden = Boolean(section);
    study.classList.toggle("active", Boolean(section));
    for (const child of study.children) {
      if (child.tagName !== "NAV") child.hidden = child !== section;
    }
    if (!target || !scroll) return;
    const panel = target.closest("details") || target.closest(".findings > div")?.querySelector("details");
    if (panel) panel.open = true;
    // Keep navigation above the experiment visible for section-level links.
    const destination = target === section ? study : target;
    destination.scrollIntoView({block:"start"});
    if (destination !== study && !destination.closest("#study")) return;
    destination.setAttribute("tabindex", "-1");
    destination.focus({preventScroll:true});
  }
  function restore() {
    if (currentURL === location.href) return;
    currentURL = location.href;
    const query = new URLSearchParams(location.search);
    if (["#film", "#series", "#watch"].includes(location.hash) ||
        (!location.hash && (query.has("episode") || query.has("t")))) {
      const id = choose(query.get("episode"));
      const meta = options.get(id) || initial;
      const requested = validTime(query.get(id === null ? "t" : "at"), meta.length);
      const sec = id === null && query.get("cut") !== "200" ? legacyTimes.get(requested) ?? requested : requested;
      if (sec !== requested) {
        history.replaceState(history.state, "", urlFor(null, sec));
        currentURL = location.href;
      }
      const back = history.state?.back;
      reveal(back ? new URL(back.url).hash : "", false);
      showPlayer(id, sec, false);
    } else {
      dismiss();
      reveal(location.hash, true);
    }
  }
  function intercept(e) {
    return e.button === 0 && !e.metaKey && !e.ctrlKey && !e.shiftKey && !e.altKey;
  }
  document.addEventListener("click",e => {
    const link = e.target.closest("a");
    if (!link || !intercept(e)) return;
    const url = new URL(link.href);
    const id = choose(url.searchParams.get("episode"));
    if (link.id === "watch" || link.id === "overview" || link.getAttribute("href") === "#film") {
      e.preventDefault();
      visit(null,0,link.id === "watch");
    } else if (link.id !== "permalink" && id !== null && url.hash === "#series" && url.origin === location.origin) {
      e.preventDefault();
      visit(id, validTime(url.searchParams.get("at"), options.get(id).length), true);
    } else if (link.getAttribute("href")?.startsWith("#")) {
      e.preventDefault();
      if (player.open) url.search = "";
      if (url.href !== location.href) history.pushState(null, "", url);
      currentURL = undefined;
      restore();
    }
  });
  chapters.forEach(b => b.addEventListener("click",() => visit(null,Number(b.dataset.time),true)));
  for (const [selector,delta] of [["#prev",-1],["#next",1]]) {
    $(selector).addEventListener("click",() => {
      const next = cards[cards.findIndex(c => c.dataset.episode === active)+delta];
      if (next) visit(next.dataset.episode);
    });
  }
  video.addEventListener("timeupdate",markChapter);
  video.addEventListener("error",() => { if (video.error) $("#media-status").hidden=false; });
  $("video source").addEventListener("error",() => {
    if (active === null && video.querySelector("source")) $("#media-status").hidden=false;
  });
  $("#copy-bib").hidden = false;
  async function copy(value,status,fallback) {
    try {
      await navigator.clipboard.writeText(value);
      status.textContent = "Copied.";
    } catch {
      status.textContent = fallback;
    }
  }
  $("#copy-bib").onclick = () => copy($("#bib").textContent,$("#bib-status"),"Select the BibTeX below or download the file.");
  $("#copy-link").onclick = () => copy($("#permalink").href,$("#copy-feedback"),"Use the episode link to copy the address.");
  window.addEventListener("popstate", restore);
  window.addEventListener("hashchange", restore);
  restore();
})();
