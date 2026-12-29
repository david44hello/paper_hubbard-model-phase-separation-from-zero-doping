-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneProjected
public import FromZero.PlaneSurface
public import FromZero.PlaneSmall
public import FromZero.PlaneVanishing
public import FromZero.PlaneGeometry
public import FromZero.PlaneDecay
public import FromZero.PlaneRates
public import FromZero.PlaneScale
public import FromZero.SelectedGrid
public import WeakExchange.InsideEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open FromZero.Labels FromZero.Leaf FromZero.Patch
open Join Coherent Absorb CellSurface FixedU.Marginal Coherent.PlanarCost
open WeakExchange.Exterior (root)
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable {U b c S ρ w δ τ η R a : ℝ}

open SquareTJ.Assembly2D

set_option maxHeartbeats 6500000 in
theorem planar_fixed : FromZero.Selected.ProjectedLaw .d2 (FromZero.setupFor .d2) := by
  have hα : 1 - thetaVal .d2 ≤ alphaMin2D := by norm_num [thetaVal,alphaMin2D]
  have hα1 : alphaMin2D ≤ 1 := by norm_num [alphaMin2D]
  have hα0 : 0 < alphaMin2D := by norm_num [alphaMin2D]
  obtain ⟨H,cT,b₀,cp,_,hcT,hb₀,hb₈,hcp,s,hs,hbud⟩ := torus_cube_budgets .d2
  obtain ⟨Ho,hHo,hind⟩ := SquareTJ.Collar2D.TruncatedPair.grid_replacement alphaMin2D
  obtain ⟨B,D,B',D',C,Rm,hB,hD,hB',hD',hC,hRm,hgain⟩ := planar_mesh
  let H₀ := max Ho ((3:ℝ)^Dim.d2.toNat * H)
  obtain ⟨C',C₂,R',hC',hC₂,_,hbr⟩ := square_projected (H₀ := H₀) (hHo.trans (le_max_left _ _))
  have hthr : (3:ℝ)^Dim.d2.toNat*H ≤ C₂ := (le_max_right _ _).trans hC₂
  have h₂ : 1 ≤ C₂ := hHo.trans ((le_max_left _ _).trans hC₂)
  obtain ⟨C₁,h₁,hwidth⟩ := hind C₂ ((le_max_left _ _).trans hC₂)
  obtain ⟨A,hA,hcmp⟩ := surface_schedule (zero_le_one.trans h₂)
  let c := planeGainConstant cT cp
  have hc : 0 < c := by unfold c planeGainConstant; positivity
  obtain ⟨b₁,hb₁,hwant⟩ := planar_b_small (planarLeading B B' C₁ (surfaceHead A)) hc
  refine ⟨min b₁ (min b₀ (1/16)),⟨by positivity,
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)⟩,c,hc,?_⟩
  intro b hb
  have hb' := hb.1
  obtain ⟨hb₁',hbb,hb16⟩ := (show b ≤ b₁ ∧ b ≤ b₀ ∧ b ≤ 1/16 by
    simpa only [le_min_iff] using hb.2)
  have hb8 : b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨hb',hbb.trans hb₈⟩
  have hbopen : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb',by linarith only [hb16]⟩
  let w := max A (max C₁ (1/b))
  have hw : 24 ≤ w := hA.trans (le_max_left _ _)
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hw0 := zero_lt_one.trans_le hw1
  have hlead := hwant b ⟨hb',hb₁'⟩ w ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨ρg,ηg,hρg,hηg,hgt⟩ := hcmp b ⟨hb',hb16⟩ w (le_max_left _ _)
  obtain ⟨ρ,ηo,hρ,hρ',hηo,hot⟩ := hwidth w ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨ηT,hηT,hbt⟩ := hbud b hb' hbb
  let η := min (min ηT ηg) (min ηo (b/2))
  have hη : 0 < η := by unfold η; positivity
  have hηb : 2*η ≤ b := by linarith only [show η ≤ b/2 from
    (min_le_right _ _).trans (min_le_right _ _)]
  obtain ⟨c₀,S₀,hc₀',_,hbt'⟩ := hbt η w hη ((min_le_left _ _).trans (min_le_left _ _)) hw1
  obtain ⟨Cg,hcg,hgc⟩ := hgt η ⟨hη,(min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨e,Sg,Ng,τg,he,hSg,hNg,hτg,hcomp⟩ := hgc cT c₀ hcT hc₀'
  obtain ⟨Cw,hcw,hoc⟩ := hot η hη ((min_le_right _ _).trans (min_le_left _ _))
  have hwc : 0 ≤ Cw := le_trans (by positivity) hcw
  let k₀ := max 1 (planarTail D D' C₁ Cw (surfaceHead A) (surfaceTail Cg))
  let γ := planeEarningRate cT c₀
  have hγ : 0 < γ := plane_earning_pos hcT hc₀'
  refine ⟨k₀,γ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hγ,?_⟩
  intro M hM c₅ _
  let a := FromZero.unitPrice .d2 b c
  have ha : 0 < a := mul_pos hc (Real.rpow_pos_of_pos hb' _)
  have hslack := slack_pos .d2 hb' hc
  have htiny : 0 < priceSlack .d2 b c / 16 := by positivity
  filter_upwards [eventually_ge_atTop S₀,eventually_ge_atTop Sg,eventually_ge_atTop Cw,
    eventually_ge_atTop (6100*cT*cp*planeGainHotFactor C C₂),
    square_spend_eventually (H := hotFactor .d2 C' C₂) M ha htiny]
    with S hs₀ hsg hsw hshot hsp
  have hs1 : 1 ≤ S := by linarith only [hcg,hSg,hsg,hw]
  obtain ⟨δ₁,δ₂,hd₁,hd₁',hd₂,hrate⟩ :=
    plane_gain_tolerances M hM hs1 hb8 hcT hcp hc₀' h₂ hC.le htiny hshot
  obtain ⟨δ,hd,hdhalf,hsp⟩ := hsp
  let τ := min τg δ
  have hτ : 0 < τ := lt_min hτg hd
  obtain ⟨Nt,hNt,htest⟩ := test_schedule (by positivity : 0 < δ/100)
  let n := max Ng Nt
  have hn : 1 ≤ n := hNg.trans (le_max_left _ _)
  obtain ⟨Ro,hRo,hrep⟩ := hoc (S+1) (by linarith) (δ/4) (by positivity)
  obtain ⟨hslow,hs_top,hstop,hpow,hμ,_⟩ := hs n hn
  let μ := fun R => Balanced.balancedMu .d2 R n (s n R)
  have hRo0 := zero_lt_one.trans_le hRo
  have hsen : ∀ᶠ R : ℝ in atTop, Ro ≤ (s n R:ℝ) := by
    obtain ⟨j,hj⟩ := exists_nat_gt Ro
    filter_upwards [hs_top.eventually_ge_atTop j] with R h
    exact hj.le.trans (Nat.cast_le.mpr h)
  let t := min e (δ/200)
  have ht : 0 < t := lt_min he.1 (by positivity)
  have htd : t ≤ δ/200 := min_le_right _ _
  have hge := hcomp (S+1) (by linarith only [hsg]) n (le_max_left _ _) τ hτ (min_le_left _ _)
  have htst : 0 < 1/(728^3/(δ/100)^2+728) := by positivity
  have hR := radius_tends .d2
  have h₀ : 0 < (1:ℝ)/100 := by norm_num
  have hv := planar_trace_small (τ := τ) (S := S+1) hd₁ hd₂
    (by linarith only [h₂] : 0 < C₂+1) hw0 hη
  have hdec := eventual_losses hd hτ (min_le_right _ _) (by linarith only [hs1] : 1 ≤ S+1)
  refine ⟨max ρ ρg,⟨hρ.trans_le (le_max_left _ _),max_le hρ' hρg.2⟩,?_⟩
  filter_upwards [hbr _ htiny,hge,hR.eventually_ge_atTop Rm,hR.eventually_ge_atTop Ro,hR.eventually hsen,
    hR.eventually (hstop.eventually (gt_mem_nhds (one_div_pos.mpr hRo0))),
    hR.eventually (hstop.eventually (gt_mem_nhds htst)),hR.eventually (hbt' n hn),
    hR.eventually (hslow.2 (1/10) (by norm_num)),
    hR.eventually (aligned_eventually_2D hw0 hρ (S+1)),
    hR.eventually (Exterior.root_grows.eventually_ge_atTop (2*(S+1))),
    hR.eventually (Metric.tendsto_nhds.mp hμ _ ht),
    hR.eventually htest,hR.eventually hdec,hR.eventually hv,
    hR.eventually (cellSides_rpow_eventually h₀ hw0),
    hR.eventually_ge_atTop 1600,hR.eventually_ge_atTop (1600*w/(1/100)),
    hR.eventually_ge_atTop (1/ρ),hR.eventually_ge_atTop (1/ρg),
    hR.eventually_ge_atTop R', hsp,hrate,trial_data .d2 hbopen,
    affordable_eventually .d2 (FromZero.setupFor .d2) M hs1 (by positivity : 0 < priceSlack .d2 b c/4),
    (Metric.tendsto_nhds.mp (initial_limit .d2) _ ht),
    eventually_gt_atTop (0:ℝ)]
    with U hbrU hgeoU hrm hro hlen hstopR hstopT hbudget hslowR hK hroot hmu
      htestU hdecU hvU hsize hr16 hlarge hp₁ hp₂ hR' hspU hrateU htrial haff hinit hu
  let R := polaronR .d2 U
  let l := smallCellSide2D R
  let l₁ := largeCellSide2D R (1/100) w
  have hr : 0 < R := polaronR_pos .d2 hu
  have hr1 : 1 ≤ R := hRm.trans hrm
  have hsN : 1 ≤ s n R := by exact_mod_cast hRo.trans hlen
  let W : Window := ⟨n,s n R,hn,hsN,alphaMin2D,hα0,hα1,1/16,by norm_num,by norm_num⟩
  have hbal : balanced .d2 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d2 hr n _
  have hwstop : (W.stop:ℝ)/R ≤ 1/Ro := le_of_lt hstopR
  rw [Real.dist_eq] at hmu
  have hm : |R^2 * μ R - kappaConst .d2| < t := hmu
  rw [Real.dist_eq] at hinit
  have hclose : |FromZero.mZero .d2 U - R^2*μ R| ≤ δ/100 := by
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hinit,abs_lt.mp hm,htd]
  have hμb : |R^2 * μ R| ≤ kappaConst .d2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hm,htd,hdhalf,Sec1.kappaConst_pos .d2]
  have hμg : |kappaConst .d2 - R^2*μ R| ≤ e := by
    rw [abs_sub_comm]; exact hm.le.trans (min_le_left _ _)
  have hpbig := (div_le_iff₀' hρ).mp hp₁
  refine ⟨FromZero.Selected.choose_width .d2 hu (max_le hρ' hρg.2)
    (hpbig.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)) hs1,?_⟩
  intro q hwidth hper
  have hq := hwidth.2
  intro m hsupport k x hx
  let y := x/8
  let ξ₀ := min e y
  let ξ := y+y-ξ₀
  have hy : 0 < y := by unfold y; positivity
  have hξ₀ : 0 < ξ₀ := lt_min he.1 hy
  have hξ : 0 < ξ := sub_pos.mpr ((min_le_right _ _).trans_lt (by linarith only [hy]))
  have hξeq : ξ₀+ξ = x/4 := by unfold ξ; ring
  have hsmall : PlanarCost.Fits R l := ⟨hsize.1,hsize.2.1⟩
  have hbig : PlanarCost.Fits R l₁ := hsize.2.2
  have hl := (fits_bounds hr1 hsmall hslowR.1 hslowR.2).2.2.1
  have hl₁ := (fits_bounds hr1 hbig hslowR.1 hslowR.2).2.2.1
  have h1000 := (hcg.trans (hSg.trans hsg)).trans hq.1
  have hp' := hper.mono hr.le (le_max_left _ _) ((div_le_iff₀' hρ).mp hp₁)
  have hpg := hper.mono hr.le (le_max_right _ _) ((div_le_iff₀' hρg.1).mp hp₂)
  have hslo : 1 ≤ (q:ℝ)/R := hs1.trans hq.1
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr).mp hslo
  have hr2 : 2 ≤ root R := by linarith only [hroot,hs1]
  have hg := noread_geometry_2D h₀ hr16 hlarge hw1 hr2 hroot h1000 hq.2
  have hq2 : 2 ≤ q := by have := hg.fine_small; have := hg.pos_small; omega
  have hst : W.stop ≤ q := by
    have hstop' := hwstop.trans (one_div_le_one_div_of_le zero_lt_one hRo)
    rw [div_one] at hstop'
    exact_mod_cast ((div_le_iff₀ hr).mp hstop').trans (by simpa using hRq : 1*R ≤ (q:ℝ))
  obtain ⟨hthin,hthin',htrunc,hchem⟩ := hdecU q l l₁ W hsmall hbig hRq hq.2 hslowR.1 hslowR.2
  obtain ⟨htrace,htrace'⟩ := hvU l l₁ q W.s hsmall hbig hslowR.1 hslowR.2 hq.2
  have hcompare := hgeoU m hsupport q hq2 hpg ⟨hsg.trans hq.1,hq.2⟩ hg W
    rfl rfl rfl hst hslowR.1 hslowR.2 (μ R) hμg (x/2) (half_pos hx)
  have hcut := hrep R hro q hq2 hp' ⟨hsw.trans hq.1,hq.2⟩ W rfl rfl hlen hwstop
    (μ R) (Balanced.balancedMu_pos .d2 hr _ _) hbal ξ hξ
  filter_upwards [hbudget (μ R) W rfl rfl hα hbal q (by omega) (hs₀.trans hq.1) ξ₀ hξ₀,
    hcompare,hcut,htrial m hsupport _ (half_pos hx),eventually_ge_atTop (14*q),
    eventually_gt_atTop (100*l+6),eventually_gt_atTop (100*l₁+6),
    eventually_ge_atTop (2^(n+3)*W.s),tendsto_natCast_atTop_atTop.eventually_ge_atTop (8/y)]
    with L hbudL hcmpL hreplace hfloor h14 hls hlg heq31 hend
  intro inst Z hz G hgr _ heq
  subst q
  have h4 := hgr.1.1
  have hev : IsEvenTorusSize L :=
    ⟨Nat.le_of_dvd (NeZero.pos _) h4,even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)⟩
  have hdiv := G.grid.divides
  have hgr' : FromZero.rangeOf G M G.k U S := ⟨hgr.1,hgr.2.1,rfl,hgr.2.2.2⟩
  obtain ⟨K,hk,hk0⟩ := hK (by linarith only [h1000,hw] : w ≤ (G.q:ℝ)/R) hq.2 hp' hdiv
  obtain ⟨p,hpC⟩ := exists_cellParams hg.pos_small (by omega : 17*l ≤ L)
  obtain ⟨p₁,hpD⟩ := exists_cellParams hg.pos_large (by omega : 17*l₁ ≤ L)
  let _ : NeZero p := ⟨Nat.ne_of_gt hpC.m_pos⟩
  let _ : NeZero p₁ := ⟨Nat.ne_of_gt hpD.m_pos⟩
  have eq31 : Eq31Pointwise (1/10) R n W.s L := ⟨hn,hsN,hslowR.1,hslowR.2,heq31⟩
  have hcond : LayerConditions L p p₁ l l₁ G.q W R w (FromZero.mZero .d2 U) (μ R) δ τ :=
    ⟨hev,hpC,hpD,hg,rfl,hRq,⟨hd,hdhalf⟩,hτ,hst,h14,hls,hlg,hclose,hμb,
      planar_stop hr hRq W hd hstopT.le,htrunc,hchem,
      htestU n W.s l G.q (le_max_right _ _) hg.pos_small (by omega) hsmall.1 hsmall.2
        hRq W rfl rfl rfl rfl L hev eq31 p hpC,
      htestU n W.s l₁ G.q (le_max_right _ _) hg.pos_large (by omega) hbig.1 hbig.2
        hRq W rfl rfl rfl rfl L hev eq31 p₁ hpD,hthin,hthin'⟩
  have hrates := hrateU G hgr'
  have hbK := hbudL K G.grid hk0 C₂ hthr Unit
  have hme := hgain (c₅ := c₅) (k := k₀) G W hu hq2 K hcond hrm hw1 h1000 hl hl₁ hgr.1 hbopen hη hηb
    (zero_le_one.trans h₁) h₂ hwc (surface_head_one (by linarith only [hA] : 1 ≤ A))
    (surface_tail_nn ((by positivity : 0 ≤ 1000*w).trans hcg)) hcT hcp hc₀' (by positivity : 0 ≤ δ/4)
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ hd.le)) hξ.le hξ₀.le hd₁.le
    hd₁' hd₂.le hrates hlead (le_max_right _ _) htrace htrace'
    (hreplace hev hdiv K hk hk0 p hpC hg.fine_small) ⟨_,hbK⟩
  rw [hξeq] at hme
  have hspend := hspU (G.scale U 0) hgr.2.2.2
  rw [← hgr.2.1] at hspend
  have hend' : 8 ≤ x/4*(L:ℝ) := ((div_le_iff₀' hy).mp hend).trans
    (mul_le_mul_of_nonneg_right (by unfold y; linarith only [hx]) (Nat.cast_nonneg _))
  have hcmp' : SquareComparison Z U m b (surfaceHead A) (surfaceTail Cg) C₂ τ η (x/2)
      hq2 p p₁ l l₁ W K := by
    unfold SquareComparison
    intro _ g u hg₀ hu₀
    exact hcmpL hev Z hz G.grid K hk hk0 p p₁ hpC hpD (min_le_left _ _) hbK hg₀ hu₀
  exact hbrU G hq2 K hR' hw0 hx hend' hc hbopen rfl hgr.1 (haff L G hgr')
    (hfloor Z hz) hcond hspend hcmp' hme

end ExactHubbard.Layout
