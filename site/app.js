"use strict";
(() => {
  const $ = s => document.querySelector(s);
  const video = $("video");
  const initial = { video: $("video source").getAttribute("src"), poster: video.getAttribute("poster"),
    track: $("video track").getAttribute("src"), title: video.getAttribute("aria-label"), length:188 };
  function trackUrl(path) {
    if (location.protocol !== "file:") return path;
    const data = JSON.parse($("#offline-captions").textContent);
    return "data:text/vtt;charset=utf-8," + encodeURIComponent(data[path]);
  }
  if (location.protocol === "file:") $("video track").src = trackUrl(initial.track);
  let selectedQuery = null;
  const cards = [...document.querySelectorAll("a[data-episode]")];
  const options = new Map(cards.map(el => [el.dataset.episode, el.dataset]));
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
    selectedQuery = location.search;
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
  function visit(id,sec=0,play=false) {
    const u = urlFor(id,sec);
    if (u.href !== location.href) history.pushState(null,"",u);
    select(id,sec,play);
    if (innerWidth <= 890) video.scrollIntoView({block:"center"});
    else $("#series").scrollIntoView({block:"start"});
    if (!play) video.focus({preventScroll:true});
  }
  function reveal() {
    const destination = document.getElementById(location.hash.slice(1));
    if (!destination) return;
    const panel = destination.closest("details.theory") ||
      (destination.id === "halving" ? destination.querySelector("details") : null);
    if (panel && !panel.open) {
      panel.open = true;
      destination.scrollIntoView();
    }
  }
  function restore() {
    const query = new URLSearchParams(location.search);
    const id = choose(query.get("episode"));
    const meta = options.get(id) || initial;
    const sec = validTime(query.get(id === null ? "t" : "at"),meta.length);
    select(id,sec,false);
    reveal();
  }
  function intercept(e) {
    return e.button === 0 && !e.metaKey && !e.ctrlKey && !e.shiftKey && !e.altKey;
  }
  document.addEventListener("click",e => {
    const link = e.target.closest("a");
    if (!link || !intercept(e)) return;
    if (link.closest(".mobile")) $(".mobile").open = false;
    const url = new URL(link.href);
    const id = choose(url.searchParams.get("episode"));
    if (link.id === "watch" || link.id === "overview" || link.getAttribute("href") === "#film") {
      e.preventDefault();
      visit(null,0,link.id === "watch");
    } else if (link.id !== "permalink" && id !== null && url.hash === "#series" && url.origin === location.origin) {
      e.preventDefault();
      visit(id,validTime(url.searchParams.get('at'),options.get(id).length));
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
  window.addEventListener("popstate",() => { if (location.search !== selectedQuery) restore(); });
  window.addEventListener("hashchange",reveal);
  restore();
})();
