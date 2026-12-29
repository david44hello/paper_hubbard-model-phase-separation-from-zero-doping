-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SpendScale
public import FromZero.GainRates
public import FromZero.MeshTheorem
public import FromZero.CubicProjected
public import FromZero.SelectedGrid
public import WeakExchange.InsideEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Selected
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys Labels Leaf Patch Coherent Absorb CellSurface FixedU.Marginal
open ExactHubbard.Layout (gainConstant earningRate earning_pos gainHotFactor)
open WeakExchange.Exterior (root readings)
open CrudeApply (pathConst)
open HubbardCoexistence.Phys.Plaquette
open WeakExchange.Flex (Mesh)
open HubbardTexture (alpha0)

lemma split_leading {x y u v : ℝ} (hu : 0 ≤ u) (h : 2 * max x y * u ≤ v) :
    x*u ≤ v/2 ∧ y*u ≤ v/2 := by
  rw [mul_assoc] at h
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left x y) hu).trans (by linarith only [h]),
    (mul_le_mul_of_nonneg_right (le_max_right x y) hu).trans (by linarith only [h])⟩

set_option maxHeartbeats 6000000 in
theorem cubic_fixed : ProjectedLaw .d3 (setupFor .d3) := by
  have hα : 1 - thetaVal .d3 ≤ alpha0 := by norm_num [thetaVal,alpha0]
  have hα1 : alpha0 ≤ 1 := by norm_num [alpha0]
  have ha2 : 1/2 ≤ alpha0 := by norm_num [alpha0]
  obtain ⟨test,CII,hII,hshift⟩ := Flex.schedule_of_ratio Flex.fixed_at_ratio
  obtain ⟨H,cT,b₀,cp,_,hcT,hb₀,hb₈,hcp,s,hs,hbud⟩ := torus_cube_budgets_with .d3 test
  obtain ⟨Ho,hHo,hind⟩ := TruncatedPair.grid_replacement alpha0
  obtain ⟨B,D,C,C₃,C₄,Rm,_,_,hC,hC₃,hC₄,hRm,hgain⟩ := Layout.mesh_gain
  obtain ⟨B',D',_,_,hproject⟩ := cubic_projected
  obtain ⟨Cref,_,hcmp⟩ := cubic_comparison
  obtain ⟨ς,hς,hς',hpath,hshell⟩ := mesh_aperture
  let H₀ := max Ho ((3:ℝ)^Dim.d3.toNat * H)
  obtain ⟨Cr,C₂,hCr,hC₂,hbr⟩ := cubic_bracket (C₂₀ := H₀) (hHo.trans (le_max_left _ _))
  have hthr : (3:ℝ)^Dim.d3.toNat*H ≤ C₂ := (le_max_right _ _).trans hC₂
  have h₂ : 1 ≤ C₂ := hHo.trans ((le_max_left _ _).trans hC₂)
  obtain ⟨C₁,h₁,hwidth⟩ := hind C₂ ((le_max_left _ _).trans hC₂)
  let c := gainConstant cT cp
  have hc : 0 < c := by unfold c gainConstant; positivity
  let C₀ := (setupFor .d3).C₀
  obtain ⟨b₁,hb₁,hwant⟩ := mesh_small (2 * max (C₁*(1+B)) (joinArea Cref C₀ C₂ ς B')) hc
  refine ⟨min b₁ (min b₀ (1/16)),⟨by positivity,
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)⟩,c,hc,?_⟩
  intro b hb
  have hb' := hb.1
  obtain ⟨hb₁',hbb,hb16⟩ := (show b ≤ b₁ ∧ b ≤ b₀ ∧ b ≤ 1/16 by
    simpa only [le_min_iff] using hb.2)
  have hb8 : b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨hb',hbb.trans hb₈⟩
  have hbopen : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb',by linarith only [hb16]⟩
  let w := max 24 (max C₁ (1/b))
  have hw : 24 ≤ w := le_max_left _ _
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hw0 := zero_lt_one.trans_le hw1
  have hlead := hwant b ⟨hb',hb₁'⟩ w ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hwall,hwall'⟩ := split_leading (by positivity) hlead
  let ζ := (1/100)/w
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hζw : ζ*w ≤ 1/100 := (div_mul_cancel₀ _ hw0.ne').le
  have hρg : 0 < ς*ζ := mul_pos hς hζ
  have hρg' : ς*ζ ≤ 1/2 := (mul_le_of_le_one_left hζ.le hς'.le).trans
    (by unfold ζ; rw [div_le_iff₀ hw0]; linarith only [hw])
  obtain ⟨ηg,hηg,hgt⟩ := hcmp ⟨hb',hb16⟩ hw hς hς' hpath hshell hζ hζw
  obtain ⟨ρ,ηo,hρ,hρ',hηo,hot⟩ := hwidth w ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨ηT,hηT,hbt⟩ := hbud b hb' hbb
  let η := min (min ηT ηg) (min ηo (b/2))
  have hη : 0 < η := by unfold η; positivity
  have hηb : 2*η ≤ b := by linarith only [show η ≤ b/2 from
    (min_le_right _ _).trans (min_le_right _ _)]
  obtain ⟨c₀,S₀,hc₀',_,hbt'⟩ := hbt η w hη ((min_le_left _ _).trans (min_le_left _ _)) hw1
  obtain ⟨cg,tg,hcg,htg,hgc⟩ := hgt (C₂ := C₂) (zero_le_one.trans h₂) hη
    ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨Cw,hcw,hoc⟩ := hot η hη ((min_le_right _ _).trans (min_le_left _ _))
  have hwc : 0 ≤ Cw := le_trans (by positivity) hcw
  let k₀ := max 1 (2 * max (C₁*D*3^Dim.d3.toNat+Cw) (joinPrice C₀ C₂ w ς ζ η D'))
  have htail : C₁*D*3^Dim.d3.toNat+Cw ≤ k₀/2 :=
    (le_max_left _ _).trans ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (le_max_right _ _))
  have htail' : joinPrice C₀ C₂ w ς ζ η D' ≤ k₀/2 :=
    (le_max_right _ _).trans ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (le_max_right _ _))
  let γ := earningRate cT c₀
  have hγ : 0 < γ := earning_pos hcT hc₀'
  refine ⟨k₀,γ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hγ,?_⟩
  intro M hM c₅ _
  let a := unitPrice .d3 b c
  have ha : 0 < a := mul_pos hc (Real.rpow_pos_of_pos hb' _)
  have hslack := slack_pos .d3 hb' hc
  have htiny : 0 < priceSlack .d3 b c / 16 := by positivity
  filter_upwards [eventually_ge_atTop S₀,eventually_ge_atTop cg,eventually_ge_atTop Cw,
    eventually_ge_atTop (333000*cT*cp*gainHotFactor C C₂),
    spend_eventually (H := hotFactor .d3 C C₂) M hCr ha htiny]
    with S hs₀ hsg hsw hshot hsp
  have hs1 : 1 ≤ S := by linarith only [hcg,hsg,hw]
  obtain ⟨δ₁,δ₂,hd₁,hd₁',hd₂,hrate⟩ :=
    Layout.gain_tolerances M hM hs1 hb8 hcT hcp hc₀' h₂ hC.le htiny hshot
  obtain ⟨δ,hd,hdhalf,hsp⟩ := hsp
  obtain ⟨e,he,he1,hsl⟩ := Exterior.choose_slack Cr hII hd
  obtain ⟨δ',hd',hde,n,hn,hfixN⟩ := hshift e he
  let τ := min tg e
  have hτ := lt_min htg he
  obtain ⟨Ro,hRo,hrep⟩ := hoc (S+1) (by linarith) (δ/4) (by positivity)
  obtain ⟨hpass,hslow,hs_top,hstop,hpow,hμ,_⟩ := hs n hn
  let μ := fun R => Balanced.balancedMu .d3 R n (s n R)
  have hRo0 := zero_lt_one.trans_le hRo
  have hsen : ∀ᶠ R : ℝ in atTop, Ro ≤ (s n R:ℝ) := by
    obtain ⟨j,hj⟩ := exists_nat_gt Ro
    filter_upwards [hs_top.eventually_ge_atTop j] with R h
    exact hj.le.trans (Nat.cast_le.mpr h)
  have hR := radius_tends .d3
  refine ⟨max ρ (ς*ζ),⟨hρ.trans_le (le_max_left _ _),max_le hρ' hρg'⟩,?_⟩
  filter_upwards [hbr _ htiny,hgc hτ (min_le_left tg e),
    hR.eventually_ge_atTop Rm,hR.eventually_ge_atTop Ro,hR.eventually hsen,
    hR.eventually (hstop.eventually (gt_mem_nhds (one_div_pos.mpr hRo0))),
    hR.eventually (mesh_lengths hw),hR.eventually (hbt' n hn),
    hR.eventually (hfixN _ hpass hslow hs_top hstop hpow),hR.eventually (Exterior.slow_window hslow),
    hR.eventually (Exterior.aligned_eventually hw0 hρ (S+1)),
    hR.eventually (Exterior.root_grows.eventually_ge_atTop (2*(S+1))),
    hR.eventually (Metric.tendsto_nhds.mp hμ _ (half_pos hd')),
    hR.eventually (Exterior.eventual_tests (hsl δ' τ hd' hde hτ (min_le_right _ _))),
    hR.eventually (Flex.readBondConst_le_readings .d3 τ),
    hR.eventually (Exterior.loss_eventual C₃ C₄ (C₂+1) τ (S+1) w η hd₁ hd₂),
    hR.eventually_ge_atTop (1/ρ),hR.eventually_ge_atTop (1/(ς*ζ)),
    hsp,hrate,trial_data .d3 hbopen,
    affordable_eventually .d3 (setupFor .d3) M hs1 (by positivity : 0 < priceSlack .d3 b c/4),
    (Metric.tendsto_nhds.mp (initial_limit .d3) _ (half_pos hd')),
    eventually_gt_atTop (0:ℝ)]
    with U hbrU hgeoU hrm hro hlen hstopR hphys hbudget hfix hslowR hK hroot hmu htest
      hbond hloss hp₁ hp₂ hspU hrateU htrial haff hinit hu
  let R := polaronR .d3 U
  have hr : 0 < R := HubbardSurface.polaronR_pos .d3 hu
  have hr1 : 1 ≤ R := hRm.trans hrm
  have hsN : 1 ≤ s n R := by exact_mod_cast hRo.trans hlen
  let W : Window := ⟨n,s n R,hn,hsN,alpha0,by linarith only [ha2],hα1,1/16,by norm_num,by norm_num⟩
  have hbal : balanced .d3 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d3 hr n _
  have hwstop : (W.stop:ℝ)/R ≤ 1/Ro := le_of_lt hstopR
  rw [Real.dist_eq] at hmu
  rw [Real.dist_eq] at hinit
  have hclose : |mZero .d3 U - R^2*μ R| ≤ δ' := by
    have hsmall : |R^2 * μ R - kappaConst .d3| < δ'/2 := hmu
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hinit,abs_lt.mp hsmall]
  have hμb : |R^2 * μ R| ≤ kappaConst .d3 + 1 := by
    have hsmall : |R^2 * μ R - kappaConst .d3| < δ'/2 := hmu
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hsmall,hde,he1,Sec1.kappaConst_pos .d3]
  have hpbig := (div_le_iff₀' hρ).mp hp₁
  refine ⟨choose_width .d3 hu (max_le hρ' hρg')
    (hpbig.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)) hs1,?_⟩
  intro q hwidth hper
  have hq := hwidth.2
  intro m hm k x hx
  let y := x/8
  have hy : 0 < y := by unfold y; positivity
  have h1000 := (hcg.trans hsg).trans hq.1
  have hp' := hper.mono hr.le (le_max_left _ _) ((div_le_iff₀' hρ).mp hp₁)
  have hpg := hper.mono hr.le (le_max_right _ _) ((div_le_iff₀' hρg).mp hp₂)
  have hslo : 1 ≤ (q:ℝ)/R := hs1.trans hq.1
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr).mp hslo
  have h42 : 42*w*R ≤ (q:ℝ) := (le_div_iff₀ hr).mp (by linarith only [h1000,hw])
  have hr2 : 2 ≤ root R := by linarith only [hroot,hs1]
  have hr' : 1 ≤ root R := by linarith
  have hbds := Exterior.length_bounds (s := W.s) hr hr' hslowR.1 hRq
  have hg := Exterior.geometry hr1 hw1 hr2 hroot h1000 hq.2 hbds
  have hq2 : 2 ≤ q := by have := hg.fine; have := hg.pos; omega
  let _ : NeZero (readings R) := ⟨by have := hg.read; omega⟩
  have hst : W.stop ≤ q := by
    have hl := hwstop.trans (one_div_le_one_div_of_le zero_lt_one hRo)
    rw [div_one] at hl
    exact_mod_cast ((div_le_iff₀ hr).mp hl).trans (by simpa using hRq : 1*R ≤ (q:ℝ))
  have hd1 : δ ≤ 1 := by linarith
  obtain ⟨hkin,hcost⟩ := Exterior.tests (W := W) hr hr' hCr hII hd' hτ hd1 hbds hμb htest.1 htest.2
  obtain ⟨hl₁,hl₂⟩ := Exterior.loss_small hC₃ hC₄ (by linarith : 0 ≤ C₂+1) hτ hη hw0
    hr hr' hq.2 hbds hloss
  have hcompare := hgeoU m hm q hq2 (hsg.trans hq.1) hpg hphys.1 hphys.2 hg (x/2) (half_pos hx)
  have hcut := hrep R hro q hq2 hp' ⟨hsw.trans hq.1,hq.2⟩ W rfl rfl hlen hwstop
    (μ R) (Balanced.balancedMu_pos .d3 hr _ _) hbal y hy
  have hbr' := hbrU hu W hbopen hw0 hg ha2 hst hslowR.2 hd hd1 hd' (hde.trans he1) hτ
    (hbond δ' hd') hx hII hclose hkin hcost
  filter_upwards [hbudget (μ R) W rfl rfl hα hbal q (by omega) (hs₀.trans hq.1) y hy,
    hfix W rfl rfl rfl rfl q hRq,hcompare,hcut,hbr',htrial m hm _ (half_pos hx),
    eventually_ge_atTop (20*(2*Exterior.side R+2))]
    with L hbudL hfx hcmpL hreplace hbound hfloor hsize
  intro inst Z hz G hgr _ heq
  subst q
  have h4 := hgr.1.1
  have hev : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos _) h4,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  have hdiv := G.grid.divides
  have hgr' : rangeOf G M G.k U S := ⟨hgr.1,hgr.2.1,rfl,hgr.2.2.2⟩
  obtain ⟨K,hk,hk0⟩ := hK (by linarith only [h1000,hw] : w ≤ (G.q:ℝ)/R) hq.2 hp' hdiv
  obtain ⟨p,hp'c⟩ := WeakExchange.Geometry.exists_validCellParams hg.pos (by omega : 17*Exterior.side R ≤ L)
  have hpC := validCellParams_iff_cellParams.mp hp'c
  have hfixL : ∀ [Flex.Mesh], Flex.fixed L G.q (Exterior.side R) W R δ' CII :=
    by intro mesh; exact @hfx inst mesh hev hdiv
  have hlayer : LayerBounds G W U b c₅ C₂ Cr (μ R) δ τ (priceSlack .d3 b c / 16) x hq2 hpC :=
    hbound G rfl hgr.1 hfixL hq2 hpC c₅
  have hspend := hspU (G.scale U 0) hgr.2.2.2 (μ R) hμb hbds.side_ratio
  rw [← hgr.2.1] at hspend
  have hme := hgain (c₅ := c₅) (Cr := Cr) (μ := μ R) (k := k₀)
    G W hu hτ hq2 hpC K hrm hsize hw1 h42 hg hgr.1 hbopen hη hηb
    (zero_le_one.trans h₁) h₂ hwc hcT hcp hc₀' (by positivity : 0 ≤ δ/4) hd.le hdhalf
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ hd.le)) hx hd₁.le
    hd₁' hd₂.le (hrateU G hgr') hwall htail hl₁ hl₂
    (hreplace hev hdiv K hk hk0 p hpC hg.fine) ⟨_,hbudL K G.grid hk0 C₂ hthr Unit⟩ hspend hlayer
  have hw₃ : w ≤ 3*G.scale U 0 := by
    rw [G.base_scale_eq]
    change 1000*w ≤ (G.q:ℝ)/polaronR .d3 U at h1000
    linarith only [hw,h1000]
  exact hproject G (hfloor Z hz) hx hc hq2 hτ (hcmpL hev hdiv Z hz) hgr.1 (haff L G hgr')
    hpC hg.fine K hk hk0 hbopen hw1 hw₃ hη hηb hwall' htail' hme

end FromZero.Selected
