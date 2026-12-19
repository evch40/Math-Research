(() => {
  "use strict";
  const DEFAULTS = Object.freeze({halfSpacingUm:80,pitchUm:500,horizonMs:1,qWmm2:.25,kWmK:130,alphaMm2S:80,offset:.25,footprintUm:0});
  const settings = Object.keys(DEFAULTS);
  const byId = id => document.getElementById(id);
  const form = byId("controls");
  const fields = Object.fromEntries(settings.map(key => [key, byId(key)]));
  const svgNS = "http://www.w3.org/2000/svg";
  const limits = Object.freeze({x1:53,x2:478,y1:37,y2:155});
  let modelApi = window.ThermalModel;
  let trendCache = null;
  let drawPending = false;
  let announcePending = false;
  let announceTimer = null;
  const fmt = (num, places=3) => Number(num).toFixed(places);
  const clean = (num, places=3) => (Math.abs(num) < .5 * 10 ** (-places) ? 0 : num);
  const signed = (num, places=3) => fmt(clean(num,places),places);
  const pretty = x => Number(x).toLocaleString("en-US", {maximumFractionDigits:1});
  const metricText = (v, suffix, precision=3) => {
    if (v !== 0 && Math.abs(v) < .5 * 10 ** -precision) {
      return (v < 0 ? "−" : "") + Math.abs(v).toExponential(1).replace("e-","e−") + " " + suffix;
    }
    return signed(v,precision).replace("-", "−") + " " + suffix;
  };
  const put = (id, value) => { byId(id).textContent = value; };
  const attachSvg = (node, params) => { for (const [key, val] of Object.entries(params)) node.setAttribute(key, val); };

  function updateControls() {
    const pitch = Number(fields.pitchUm.value);
    fields.footprintUm.max = String(pitch);
    const state = Object.fromEntries(settings.map(key => [key, Number(fields[key].value)]));
    state.footprintUm = Math.min(pitch,state.footprintUm);
    const labels = {
      halfSpacingUm:pretty(state.halfSpacingUm)+" µm", pitchUm:pretty(state.pitchUm)+" µm",
      horizonMs:fmt(state.horizonMs,2)+" ms", qWmm2:fmt(state.qWmm2,2)+" W/mm²",
      kWmK:pretty(state.kWmK)+" W/(m·K)", alphaMm2S:pretty(state.alphaMm2S)+" mm²/s",
      offset:Math.round(100*state.offset)+"% of pitch", footprintUm:pretty(state.footprintUm)+" µm",
    };
    for (const [key,text] of Object.entries(labels)) {
      put("value-"+key,text);
      fields[key].setAttribute("aria-valuetext",text);
    }
    byId("probe-node").setAttribute("aria-pressed",String(state.offset === 0));
    byId("probe-quarter").setAttribute("aria-pressed",String(state.offset === .25));
    return state;
  }

  function blend(neutral, active, w) {
    return "rgb(" + neutral.map((v,i) => Math.round(v + w * (active[i]-v))).join(",") + ")";
  }
  function drawField(state, result) {
    const x1=limits.x1, w=limits.x2-x1, amp=result.amplitudeK;
    const contrast = amp === 0 ? 0 : Math.min(1,.24+.76*Math.tanh(amp/.12));
    const spectrum=byId("field-spectrum");
    const stops=[];
    for (let j=0;j<=36;j++) {
      const frac=j/36;
      const value=Math.sin(2*Math.PI*frac);
      const stop=document.createElementNS(svgNS,"stop");
      const base=[233,239,242], color=value>=0?[190,76,49]:[49,105,143];
      attachSvg(stop,{offset:(100*frac)+"%","stop-color":blend(base,color,Math.abs(value)*contrast)});
      stops.push(stop);
    }
    spectrum.replaceChildren(...stops);
    const px=x1+w*state.offset;
    attachSvg(byId("probe-line"),{x1:px,x2:px});
    byId("probe-dot").setAttribute("cx",px);
    const footprintWidth=w*state.footprintUm/state.pitchUm;
    attachSvg(byId("footprint-line"),{
      x1:Math.max(x1,px-footprintWidth/2),x2:Math.min(limits.x2,px+footprintWidth/2),
      visibility:footprintWidth>0?"visible":"hidden",
    });
    put("legend-cool",metricText(-amp,"K"));
    put("legend-hot",metricText(amp,"K"));
    put("field-desc","At "+fmt(state.horizonMs,2)+" milliseconds, the outer faces match, and the temperature change across the buried tier ranges from "+metricText(-amp,"K")+" to "+metricText(amp,"K")+". The probe at "+Math.round(state.offset*100)+" percent of pitch reads "+metricText(result.footprintK,"K")+". The schematic clips the footprint at the drawing edges; the model averages the periodic field.");
  }

  function chooseTrendDomain(t) {
    if (t<=.25) return .25;
    if (t<=1) return 1;
    if (t<=2) return 2;
    if (t<=5) return 5;
    if (t<=10) return 10;
    return 25;
  }
  function chartLabel(x) {
    if (!x) return "0";
    if (x<.001) return x.toExponential(1).replace("e-","e−");
    return Number(x.toPrecision(2)).toString();
  }
  function drawTrend(state, current) {
    const maxT=chooseTrendDomain(state.horizonMs);
    const key=[state.halfSpacingUm,state.pitchUm,state.qWmm2,state.kWmK,state.alphaMm2S,maxT].join("|");
    const {x1,x2,y1,y2}=limits;
    if (!trendCache || trendCache.key!==key) {
      const series=[];
      const count=48;
      let peak=0;
      for (let i=0;i<=count;i++) {
        const t=maxT*(i/count)**2;
        const amp=i===0?0:modelApi.sineWitness({...state,horizonMs:t,offset:.25,footprintUm:0}).amplitudeK;
        peak=Math.max(peak,amp);
        series.push([t,amp]);
      }
      const ymax=peak ? 1.08*peak : .01;
      trendCache={key,series,ymax};
      const coords=series.map(([t,a])=>[x1+(x2-x1)*t/maxT,y2-(y2-y1)*a/ymax]);
      const line=coords.map(([x,y],i)=>(i?"L":"M")+x.toFixed(2)+" "+y.toFixed(2)).join(" ");
      byId("trend-line").setAttribute("d",line);
      byId("trend-area").setAttribute("d",line+" L"+x2+" "+y2+" L"+x1+" "+y2+" Z");
      put("chart-end",String(maxT));
      put("chart-middle-time",Number((maxT/2).toPrecision(3)).toString());
      put("chart-max",chartLabel(ymax));
      put("chart-mid",chartLabel(ymax/2));
    }
    const px=x1+(x2-x1)*state.horizonMs/maxT;
    const py=y2-(y2-y1)*current.amplitudeK/trendCache.ymax;
    attachSvg(byId("trend-cursor"),{x1:px,x2:px});
    attachSvg(byId("trend-point"),{cx:px,cy:py});
    put("trend-caption","At "+fmt(state.horizonMs,2)+" ms: "+metricText(current.amplitudeK,"K")+". Steady limit for this disturbance: "+metricText(current.steadyAmplitudeK,"K")+".");
    put("trend-desc","Shows the model's buried peak temperature gap between time zero and "+maxT+" milliseconds. The selected time is "+fmt(state.horizonMs,2)+" milliseconds, with a gap of "+metricText(current.amplitudeK,"K")+".");
  }

  function redraw() {
    drawPending=false;
    if (!modelApi || typeof modelApi.sineWitness !== "function") {
      byId("model-error").hidden=false;
      return;
    }
    const announce=announcePending;
    announcePending=false;
    const state=updateControls();
    try {
      const data=modelApi.sineWitness(state);
      const footprint=Math.abs(data.footprintK)<1e-14?0:data.footprintK;
      const cleanData={...data,footprintK:footprint};
      put("amplitude",metricText(data.amplitudeK,"K"));
      put("exterior","0 K");
      put("probe-value",metricText(footprint,"K"));
      put("guard-amplitude",metricText(data.guardCompensationWmm2,"W/mm²"));
      put("probe-note",state.footprintUm>0?("Average over "+pretty(state.footprintUm)+" µm"):
        (state.offset===0?"At a node":(state.offset===.25?"At ¼ pitch":("At "+Math.round(100*state.offset)+"% of pitch"))));
      drawField(state,cleanData);
      drawTrend(state,cleanData);
      byId("model-error").hidden=true;
      if (announce) {
        clearTimeout(announceTimer);
        announceTimer=setTimeout(()=>{
          put("announcer","Buried peak gap "+metricText(data.amplitudeK,"K")+". Buried probe difference "+metricText(footprint,"K")+". Outside readings match.");
        },130);
      }
    } catch (e) {
      byId("model-error").hidden=false;
      put("model-error","This set of inputs could not be calculated. Reset the lab to restore the default scenario.");
      for (const id of ["amplitude","exterior","probe-value","guard-amplitude"]) { put(id,"—"); }
      console.error("Thermal model calculation failed",e);
    }
  }

  function schedule(announce=false) {
    announcePending=announcePending||announce;
    if (!drawPending) {
      drawPending=true;
      requestAnimationFrame(redraw);
    }
  }

  function licenseLink(id,url) {
    if (!url) return;
    try {
      const parsed=new URL(url);
      if (parsed.protocol!=="https:") return;
      const link=byId(id);
      link.href=parsed.href;
      link.hidden=false;
    } catch {
      // Static lab works without optional source links.
    }
  }
  function loadExamples() {
    const data=window.ThermalExamples;
    if (!data || !Array.isArray(data.presets)) return;
    for (const id of ["four-meters","sixteen-meters","weak-bottom"]) {
      const ex=data.presets.find(item=>item.id===id);
      if (!ex || !Number.isFinite(ex.activeStackPeakGap_K) || !Number.isFinite(ex.buriedPointGap_K)) continue;
      const el=byId("bench-"+id);
      const isWeak=id==="weak-bottom";
      el.querySelector(".bench-count").textContent=isWeak?"Weak bottom cooling":(ex.tileCount+" middle-tier power meters");
      el.querySelector("h3").textContent=isWeak?"≈0 K":metricText(ex.activeStackPeakGap_K,"K");
      el.querySelector("p:last-child").textContent=isWeak?
        ("The hottest point in the middle tier differs by "+metricText(ex.buriedPointGap_K,"K")+", but another tier sets the same stack peak in both workloads."):
        ("Whole-active-stack peak gap over "+Number(ex.observationTime_s*1000).toFixed(0)+" ms with symmetric cooling.");
    }
    const source=data.source||{};
    licenseLink("research-link",source.paperUrl);
    licenseLink("benchmark-link",source.benchmarkUrl);
    licenseLink("benchmark-json",source.modalJsonUrl);
  }

  form.addEventListener("input",()=>schedule());
  form.addEventListener("change",()=>schedule(true));
  form.addEventListener("submit",e=>e.preventDefault());
  for (const [id,time] of [["time-early",.01],["time-mid",.1],["time-default",1]]) {
    byId(id).addEventListener("click",()=>{ fields.horizonMs.value=String(time); schedule(true); });
  }
  byId("probe-node").addEventListener("click",()=>{ fields.offset.value="0"; schedule(true); });
  byId("probe-quarter").addEventListener("click",()=>{ fields.offset.value=".25"; schedule(true); });
  byId("reset").addEventListener("click",()=>{
    fields.footprintUm.max=String(DEFAULTS.pitchUm);
    for (const [key,value] of Object.entries(DEFAULTS)) fields[key].value=String(value);
    schedule(true);
  });
  loadExamples();
  redraw();
})();
