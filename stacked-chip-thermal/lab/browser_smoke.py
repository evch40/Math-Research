from playwright.sync_api import sync_playwright
from pathlib import Path
import os, sys
base=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parent).resolve()
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=os.environ.get("CHROME_BIN"),headless=True,args=["--no-sandbox","--disable-dev-shm-usage","--use-gl=angle","--use-angle=swiftshader-webgl","--enable-unsafe-swiftshader"])
    print("Chromium",browser.version)
    for w,h,f in [(1365,900,"thermal-telemetry-lab.html"),(390,844,"index.html"),(360,780,"thermal-telemetry-lab.html")]:
        ctx=browser.new_context(viewport={"width":w,"height":h},device_scale_factor=1,offline=True)
        page=ctx.new_page(); errors=[];remote=[]
        page.on("pageerror",lambda e: errors.append(str(e)))
        page.on("request",lambda r: remote.append(r.url) if r.url.startswith(("http://","https://")) else None)
        page.goto((base/f).as_uri()); page.wait_for_function("document.querySelector('#amplitude').textContent.includes('K') && Number.parseFloat(document.querySelector('#amplitude').textContent)>0")
        val=lambda s:page.locator("#"+s).inner_text()
        assert page.title()=="Thermal Telemetry Lab" and page.locator("#model-error").is_hidden()
        assert not errors and not remote,(errors,remote)
        assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth"),"overflow"
        assert val("amplitude")==val("probe-value") and "0.058" in val("amplitude"),val("amplitude")
        assert "0.800" in val("bench-four-meters") and "0.728" in val("bench-sixteen-meters") and "≈0 K" in val("bench-weak-bottom")
        page.keyboard.press("Tab");assert page.locator(".skip").evaluate("n=>n===document.activeElement")
        page.keyboard.press("Enter");assert page.url.endswith("#lab")
        page.locator("#probe-node").click();page.wait_for_function("parseFloat(document.querySelector('#probe-value').textContent)===0")
        page.locator("#probe-quarter").click();page.wait_for_function("parseFloat(document.querySelector('#probe-value').textContent)>0")
        page.locator("#time-early").click();page.wait_for_function("document.querySelector('#value-horizonMs').textContent.includes('0.01')")
        page.locator("#time-mid").click();page.wait_for_function("parseFloat(document.querySelector('#horizonMs').value)===0.1")
        page.locator("#qWmm2").focus();page.keyboard.press("Home");page.wait_for_function("parseFloat(document.querySelector('#amplitude').textContent)===0")
        page.locator("#reset").click();page.wait_for_function("parseFloat(document.querySelector('#amplitude').textContent)>0")
        page.locator(".advanced summary").click();page.locator("#footprintUm").focus();page.keyboard.press("End");page.wait_for_function("parseFloat(document.querySelector('#probe-value').textContent)===0")
        page.locator("#reset").click();page.locator(".advanced summary").click()
        page.locator("#horizonMs").focus();page.keyboard.press("Home");page.wait_for_function("parseFloat(document.querySelector('#amplitude').textContent)===0")
        page.locator("#reset").click();page.wait_for_function("parseFloat(document.querySelector('#amplitude').textContent)>0")
        page.evaluate("window.scrollTo({top:0,behavior:'instant'})"); page.wait_for_timeout(100)
        if os.environ.get('LAB_SCREENSHOTS'): page.screenshot(path=str(Path(os.environ['LAB_SCREENSHOTS'])/('lab-'+str(w)+'.png')))
        if w==1365 and os.environ.get('LAB_SCREENSHOTS'):
            page.locator("#lab").scroll_into_view_if_needed();page.evaluate("window.scrollTo({top:document.querySelector('#lab').getBoundingClientRect().top+window.scrollY-16,behavior:'instant'})");page.wait_for_timeout(150);page.screenshot(path=str(Path(os.environ['LAB_SCREENSHOTS'])/'lab-dashboard.png'))
        if w==390 and os.environ.get('LAB_SCREENSHOTS'):
            page.locator("#amplitude").scroll_into_view_if_needed();page.wait_for_timeout(200);page.screenshot(path=str(Path(os.environ['LAB_SCREENSHOTS'])/'lab-mobile-field.png'))
        print(w,f,"keys + changes + benchmark + 0 remote requests + 0 JS exceptions OK",val("amplitude"))
        assert not errors and not remote
        ctx.close()
    browser.close()
