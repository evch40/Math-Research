"use strict";
// Replay from the pinned research checkout:
// node --test test-thermal-examples.cjs
// THERMAL_RECORDING_DIR=/path/to/stacked-chip-thermal node --test test-thermal-examples.cjs
// Set THERMAL_EXAMPLES_JS to the path of thermal-examples.js if not alongside this file.
const assert = require("node:assert/strict");
const {readFileSync} = require("node:fs");
const {join} = require("node:path");
const vm = require("node:vm");
const {test} = require("node:test");

function validate(code, modalRows, sparseRows) {
  const browser = vm.createContext({window:{}});
  const node = vm.createContext({module:{exports:{}}});
  vm.runInContext(code, browser, {filename:"thermal-examples.js",timeout:1000});
  vm.runInContext(code, node, {filename:"thermal-examples.js",timeout:1000});
  const data = JSON.parse(JSON.stringify(browser.window.ThermalExamples));

  test("works in a classic script and CommonJS with identical immutable data", () => {
    assert.deepEqual(JSON.parse(JSON.stringify(node.module.exports)), data);
    assert.equal(Object.isFrozen(browser.window.ThermalExamples), true);
    assert.equal(Object.isFrozen(node.module.exports.presets[0].snapshotMiddlePointGap_K),true);
    assert.match(data.source.commit, /^[a-f0-9]{40}$/);
    for (const key of ["benchmarkUrl","modalJsonUrl","sparseJsonUrl","paperUrl","solverUrl"]) {
      const link = new URL(data.source[key]);
      assert.equal(link.hostname, "github.com");
      assert.ok(link.pathname.includes(data.source.commit));
    }
  });

  test("modal cards match the original signed numeric fields, metadata, and horizon", () => {
    assert.deepEqual(data.presets.map(a=>a.id), ["four-meters","sixteen-meters","weak-bottom"]);
    assert.deepEqual(data.presets.map(a=>a.sourceRow), [5,9,11]);
    assert.deepEqual(data.presets.map(a=>a.tileCount), [4,16,4]);
    for (const a of data.presets) {
      const row = modalRows[a.sourceRow];
      const keys = {
        buriedPointGap_K:"midpoint_delta_final_K",
        activeStackPeakGap_K:"peak_delta_over_all_active_layers_and_times_K",
        exteriorResidual_K:"trace_residual_K",
        powerDensityMin_W_mm2:"active_min_power_W_mm2",
        powerDensityMax_W_mm2:"active_max_power_W_mm2",
        lateralCellsPerAxis:"nx",
        dt_s:"dt_s",
        tilesPerAxis:"tiles_per_dimension",
        siliconSubcells:"silicon_subcells",
        bondSubcells:"bond_subcells",
        bondResistance_K_mm2_W:"bond_areal_R_K_mm2_W",
        bottomCooling_W_m2K:"bottom_h_W_m2K",
        tilePowerResidual_W:"tile_power_residual_W",
        centeredSymmetricProbeGap_K:"centered_symmetric_probe_gap_K",
        offCenterPeakProbeGap_K:"off_center_peak_probe_gap_K",
        snapshotMiddlePointGap_K:"snapshot_middle_point_gap_K"
      };
      for (const [field,original] of Object.entries(keys)) assert.deepEqual(a[field],row[original],field);
      assert.equal(a.observationTime_s,0.15);
      assert.equal(a.topCooling_W_m2K,20000);
      assert.equal(row.nx,row.ny);
      assert.equal(a.tileCount,a.tilesPerAxis**2);
      assert.equal(a.meterPitch_mm,10/a.tilesPerAxis);
      assert.ok(a.powerDensityMin_W_mm2>0);
      assert.ok(a.powerDensityMax_W_mm2<data.models.modal.activeLocalCap_W_mm2);
      assert.ok(a.exteriorResidual_K<1.3e-14);
      assert.equal(a.buriedPointErrorLowerBound_K,a.buriedPointGap_K/2);
      assert.equal(a.activeStackPeakErrorLowerBound_K,a.activeStackPeakIndistinguishableAtRoundoff?0:Math.abs(a.activeStackPeakGap_K)/2);
    }
  });

  test("weak cooling leaves a buried-site gap without a meaningful stack-peak gap", () => {
    const weak = data.presets.find(a=>a.id==="weak-bottom");
    assert.equal(weak.bottomCooling_W_m2K,20);
    assert.equal(weak.topCooling_W_m2K,20000);
    assert.ok(weak.buriedPointGap_K>0.799 && weak.buriedPointGap_K<0.801);
    assert.ok(Math.abs(weak.activeStackPeakGap_K)<1.3e-14);
    assert.equal(weak.activeStackPeakIndistinguishableAtRoundoff,true);
    assert.equal(weak.activeStackPeakErrorLowerBound_K,0);
  });

  test("separate compact-bump and tiny optimum fields match their distinct source metrics", () => {
    assert.equal(data.models.sparse.refinements.length,9);
    assert.equal(data.models.tinyLP.placements.length,5);
    for (const a of data.models.sparse.refinements) {
      const row = sparseRows[a.sourceKey][a.sourceRow];
      assert.equal(a.lateralCellsPerAxis,row.n);
      assert.equal(a.tilesPerAxis,row.tiles_per_dimension);
      assert.equal(a.wholeRecordActivePeakGap_K,row.whole_record_peak_gap_K);
      assert.equal(data.models.sparse.horizon_s,row.stop_s);
      assert.equal(data.models.sparse.timeStep_s,row.dt_s);
    }
    for (const a of data.models.tinyLP.placements) {
      const row = sparseRows.small_physical_point.point_sensor_placement[a.id];
      assert.deepEqual(a.observedLateralCells,row.observed_lateral_cells);
      assert.equal(a.maxFinalMiddlePeakRiseFromBaseline_K,row.max_middle_peak_delta_K);
      assert.equal(a.maximizerLateralCell,row.maximizer_lateral_cell);
    }
  });
}

module.exports = {validate};
if (require.main === module) {
  const dir = process.env.THERMAL_RECORDING_DIR || join(__dirname, "..");
  const source = process.env.THERMAL_EXAMPLES_JS || join(__dirname, "thermal-examples.js");
  validate(readFileSync(source,"utf8"),
    JSON.parse(readFileSync(join(dir,"recorded_modal.json"),"utf8")),
    JSON.parse(readFileSync(join(dir,"recorded_sparse.json"),"utf8")));
}
