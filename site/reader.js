"use strict";
(() => {
  const $ = s => document.querySelector(s);
  const all = s => Array.from(document.querySelectorAll(s));
  const toc = $("#toc");
  const menu = $("#menu");
  const theme = $("#theme");
  const back = $("#return");
  const progress = $("#progress");
  const search = $("#search");
  const pageField = $("#jump");
  const sheets = all(".sheet");
  const alternate = $("#switch");
  let scale = 1;
  function currentPage() {
    const line = document.querySelector("header").clientHeight + 45;
    return sheets.find(el=>el.getBoundingClientRect().bottom > line) || sheets.at(-1);
  }
  function zoom(value) {
    const page = currentPage();
    const before = page.getBoundingClientRect();
    const y = innerHeight / 2;
    const x = innerWidth / 2;
    scale = Math.min(3,Math.max(0.65,value));
    document.body.style.setProperty("--zoom",scale);
    $("#fit").textContent = Math.round(scale*100)+"%";
    const after = page.getBoundingClientRect();
    scrollBy(after.left + (x-before.left)*after.width/before.width - x,
             after.top + (y-before.top)*after.height/before.height - y);
  }
  if (pageField) {
    $("#smaller").onclick = () => zoom(scale/1.2);
    $("#larger").onclick = () => zoom(scale*1.2);
    $("#fit").onclick = () => zoom(1);
    pageField.onchange = () => {
      const number = Math.max(1,Math.min(sheets.length,Math.round(Number(pageField.value))||1));
      pageField.value=number;
      location.hash = "page-"+number;
      sheets[number-1].scrollIntoView();
    };
    pageField.onkeydown = e => { if(e.key==="Enter") {e.preventDefault();pageField.blur();} };
  }
  const contents = all('#toc > a[href^="#"]').map(link => [link, document.getElementById(link.hash.slice(1))]);
  let previous;
  let returnTo;
  let queued = false;

  function setTheme(dark) {
    document.documentElement.classList.toggle("dark", dark);
    const title = dark ? "Use light theme" : "Use dark theme";
    theme.title = title;
    theme.setAttribute("aria-label", title);
  }
  try { setTheme(localStorage.getItem("reader-theme") === "dark"); } catch {}
  theme.hidden = false;
  theme.onclick = () => {
    const dark = !document.documentElement.classList.contains("dark");
    setTheme(dark);
    try { localStorage.setItem("reader-theme", dark ? "dark" : "light"); } catch {}
  };

  function toggle(open) {
    toc.classList.toggle("open", open);
    menu.setAttribute("aria-expanded", String(open));
    if (open) {
      const current = toc.querySelector("[aria-current]") || toc.querySelector("a");
      current.focus({preventScroll:true});
      toc.scrollTop = current.offsetTop - 80;
    }
  }
  menu.setAttribute("aria-controls", "toc");
  menu.setAttribute("aria-expanded", "false");
  menu.onclick = e => { e.preventDefault(); toggle(!toc.classList.contains("open")); };
  document.addEventListener("keydown", e => {
    if (e.key === "Escape" && toc.classList.contains("open")) {
      toggle(false);
      menu.focus();
    }
  });
  document.addEventListener("click", e => {
    const link = e.target.closest("a");
    if (e.target.closest(".close")) {
      e.preventDefault();
      toggle(false);
      menu.focus();
      return;
    }
    if (link !== menu && (link || !toc.contains(e.target))) toggle(false);
    if (!link || e.ctrlKey || e.metaKey || e.shiftKey) return;
    if (link.matches(".xref")) {
      returnTo = link;
      back.hidden = false;
    } else {
      back.hidden = true;
    }
    if (search && link.hash && link.hash.startsWith("#sym:") && search.value) {
      search.value = "";
      filter();
    }
  });
  back.onclick = () => {
    back.hidden = true;
    if (!returnTo) return;
    returnTo.focus({preventScroll:true});
    returnTo.scrollIntoView({block:"center"});
    const anchor = returnTo.closest("section[id],figure[id],div[id]") || previous;
    if (anchor) history.replaceState(null, "", anchor.hash || "#" + anchor.id);
  };

  function update() {
    queued = false;
    const height = document.documentElement.scrollHeight - window.innerHeight;
    if(pageField && document.activeElement!==pageField) pageField.value=currentPage().dataset.page;
    progress.style.transform = "scaleX(" + Math.min(1, Math.max(0, scrollY / (height || 1))) + ")";
    let active;
    for (const [link,node] of contents) {
      if (node.hidden) continue;
      if (active && node.getBoundingClientRect().top > 162 && scrollY < height-2) break;
      active = link;
    }
    if (previous === active) return;
    if (previous) previous.removeAttribute("aria-current");
    previous = active;
    if (!active) return;
    active.setAttribute("aria-current","location");
    alternate.hash = active.hash;
    if (toc.clientHeight && !toc.matches(":hover") && !toc.classList.contains("open")) {
      const y = active.offsetTop - toc.scrollTop;
      if (y < 10 || y + active.clientHeight > toc.clientHeight - 12) toc.scrollTop = active.offsetTop - 96;
    }
  }
  function schedule() {
    if (!queued) { queued = true; requestAnimationFrame(update); }
  }
  function filter() {
    const query = search.value.trim().toLowerCase();
    let count = 0;
    for (const [link, section] of contents) {
      const match = section.querySelector("h2").textContent.toLowerCase().includes(query);
      for (const row of section.querySelectorAll("dl>div")) {
        row.hidden = !(match || row.textContent.toLowerCase().includes(query));
        if (!row.hidden) count++;
      }
      section.hidden = !section.querySelector("dl>div:not([hidden])");
      link.hidden = section.hidden;
    }
    $("#lookup output").textContent = count ? count + (count === 1 ? " entry" : " entries") : "No matches. Try another name or symbol.";
    schedule();
  }
  if (search) {
    $("#lookup").hidden = false;
    search.addEventListener("input", filter);
    filter();
  }
  function edges(node) {
    node.classList.toggle("pan-left", node.scrollLeft > 2);
    node.classList.toggle("pan-right", node.scrollLeft + node.clientWidth < node.scrollWidth - 2);
  }
  function fit() {
    if(pageField){schedule();return;}
    // Only long expressions scroll. Ordinary inline formulas retain their text baseline.
    for (const node of all("article .scroll-math")) {
      node.classList.remove("scroll-math","pan-left","pan-right");
      node.removeAttribute("tabindex");
      node.removeAttribute("aria-label");
    }
    const math = all("p .katex,li .katex,h5 .katex,dd .katex,dt .katex,figcaption .katex");
    const wide = math.filter(node => !node.closest(".formula") && node.parentElement.clientWidth &&
      [...node.querySelectorAll(".katex-html > .base")].some(base => base.offsetWidth > node.parentElement.clientWidth - 4));
    for (const node of wide) node.classList.add("scroll-math");
    for (const node of all(".formula,.tablewrap,.scroll-math")) {
      edges(node);
      node.onscroll = () => edges(node);
      if (node.scrollWidth > node.clientWidth + 1) {
        node.tabIndex = 0;
        node.setAttribute("aria-label", "Scroll horizontally to read the full expression or table");
      } else {
        node.removeAttribute("tabindex");
        node.removeAttribute("aria-label");
      }
    }
    schedule();
  }
  window.addEventListener("scroll", schedule, {passive:true});
  window.addEventListener("hashchange", schedule);
  let timer;
  window.addEventListener("resize", () => { clearTimeout(timer); timer = setTimeout(fit,150); });
  const initial = location.hash;
  document.fonts.ready.then(() => {
    fit();
    if (initial && initial === location.hash) document.getElementById(decodeURIComponent(initial.slice(1)))?.scrollIntoView();
  });
  update();
})();
