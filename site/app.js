"use strict";
const $ = selector => document.querySelector(selector);
const video = $("video");
const buttons = [...document.querySelectorAll("[data-time]")];
const chapters = buttons.map(b => Number(b.dataset.time));

function markChapter() {
  const current = chapters.filter(t => t <= video.currentTime + 0.01).pop();
  buttons.forEach((b, i) => {
    if (chapters[i] === current) b.setAttribute("aria-current", "time");
    else b.removeAttribute("aria-current");
  });
}
function startAt(t) {
  video.currentTime = t;
  markChapter();
  video.play().catch(() => video.focus({ preventScroll: true }));
}
video.addEventListener("timeupdate", markChapter);
buttons.forEach((b, i) => b.addEventListener("click", () => {
  startAt(chapters[i]);
  history.replaceState(null, "", "?t=" + chapters[i] + "#film");
  if (innerWidth <= 890) video.scrollIntoView({block:"center"});
}));
$("#watch").addEventListener("click", () => {
  if (location.search) history.replaceState(null, "", location.pathname);
  startAt(0);
});
const t = Number(new URLSearchParams(location.search).get("t"));
if (Number.isFinite(t) && t > 0 && t < 188) {
  const cue = () => { video.currentTime = t; markChapter(); };
  if (video.readyState) cue();
  else video.addEventListener("loadedmetadata", cue, {once:true});
}
markChapter();

const svg = $("#paths");
const tip = $("#tooltip");
const size = $("#size");
const assets = [...document.querySelectorAll("[data-asset]")];
const data = JSON.parse($("#price-data").textContent);
const NS = "http://www.w3.org/2000/svg";
const colors = ["#ffc16c", "#65e5c3"];
const left=59, right=546, topY=17, bottom=213;
let selected=1, series, crosshair, dots, ordinate;
const x = fraction => left + (right-left)*fraction;
const change = (v,unit) => (v < 0 ? "−" : v > 0 ? "+" : "") + Math.abs(v).toFixed(2) + unit;
function add(tag, attrs, label) {
  const el=document.createElementNS(NS, tag);
  Object.entries(attrs).forEach(([k,v]) => el.setAttribute(k,String(v)));
  if(label) el.textContent=label;
  svg.append(el);
  return el;
}
function format(v) {
  // Both scales show simple price change. Only the display unit changes.
  return size.value === "2" ? change(100*v," bp") : change(v,"%");
}
function clearCursor() {
  tip.hidden=true;
  crosshair?.setAttribute("visibility","hidden");
  dots?.forEach(d => d.setAttribute("visibility","hidden"));
}
function draw() {
  clearCursor();
  svg.replaceChildren();
  assets.forEach((a,i) => a.setAttribute("aria-pressed",String(i===selected)));
  $("#plotTitle").textContent="Price change · Asset " + "ABC"[selected];
  series=data[size.value].map(rows => rows[selected].map(price => 100*(price-1)));
  const step=size.value==="2" ? .5 : 5;
  const peak=Math.max(...series.flat().map(Math.abs));
  const extent=Math.max(2*step,Math.ceil(peak/(2*step))*2*step);
  ordinate=v => topY+(bottom-topY)*(.5-v/(2*extent));
  for(let i=-2;i<=2;i++) {
    const value=i*extent/2, y=ordinate(value);
    add("line",{x1:left,x2:right,y1:y,y2:y,class:i?"grid":"zero"});
    add("text",{x:left-12,y:y+5,"text-anchor":"end"}, (value<0?"−":"")+ Math.abs(value) + "%");
  }
  add("text",{x:left,y:244},"Start");
  add("text",{x:(left+right)/2,y:244,"text-anchor":"middle"},"Execution time →");
  add("text",{x:right,y:244,"text-anchor":"end"},"Close");
  series.forEach((values,j) => {
    const points=values.map((v,i) => x(i/(values.length-1)).toFixed(2)+","+ordinate(v).toFixed(2)).join(" ");
    add("polyline",{points,fill:"none",stroke:colors[j],"stroke-width":3.1,"stroke-linejoin":"round",pathLength:1});
    add("circle",{cx:right,cy:ordinate(values.at(-1)),r:4.8,fill:colors[j],stroke:"#0c141b","stroke-width":1.4});
    document.querySelectorAll(".legend strong")[j].textContent=format(values.at(-1));
  });
  crosshair=add("line",{y1:topY,y2:bottom,stroke:"#95a8ab",visibility:"hidden"});
  dots=colors.map(color=>add("circle",{r:5,fill:color,stroke:"#000",visibility:"hidden"}));
}
svg.addEventListener("pointermove", e => {
  const rect=svg.getBoundingClientRect();
  const frac=((e.clientX-rect.left)*560/rect.width-left)/(right-left);
  if (frac < 0 || frac > 1) return clearCursor();
  const n=series[0].length-1, idx=Math.round(n*frac), pos=x(idx/n);
  crosshair.setAttribute("x1",pos);
  crosshair.setAttribute("x2",pos);
  crosshair.setAttribute("visibility","visible");
  dots.forEach((dot,i) => {
    dot.setAttribute("cx",pos);
    dot.setAttribute("cy",ordinate(series[i][idx]));
    dot.setAttribute("visibility","visible");
  });
  tip.textContent=Math.round(100*idx/n)+"% elapsed · "+series.map(s=>format(s[idx])).join(" / ");
  tip.hidden=false;
});
["pointerleave","pointercancel","pointerup"].forEach(type=>svg.addEventListener(type,clearCursor));
assets.forEach((b,i)=>b.addEventListener("click",()=>{selected=i;draw();}));
size.addEventListener("change",draw);
draw();
