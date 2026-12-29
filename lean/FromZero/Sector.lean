-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Limit
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {U : ℝ} {D : Setup} {Z : Potential d L}

theorem transformed_trial (ha : Applies D U Z) {h : ℕ} (hh : h ≤ torusSites d L) :
    ∃ ψ ∈ sectorH d L h, ‖ψ‖ = 1 ∧ expect (Z.ham U) ψ = rawH d L U h := by
  obtain ⟨Y,_,he,hs,_⟩ := ha.2.2.2
  obtain ⟨χ,hχ,hn⟩ := projected_nonzero d L h
  have hv : ∃ ψ ∈ sectorH d L h, ψ ≠ 0 := ⟨χ,hχ.2,hn⟩
  let A := hubbardModelOp (torusGraph d.toNat L) U
  obtain ⟨φ,hφ,h1,hmin⟩ := exists_groundVector A _ hv
  refine ⟨Y φ,(hs _ φ).mpr hφ,(Y.norm_map _).trans h1,?_⟩
  rw [raw_actual U hh,← he]
  have heq : conjugate Y A (Y φ) = Y (A φ) := by
    change Y (A (Y.symm (Y φ))) = _
    rw [Y.symm_apply_apply]
  change expect (conjugate Y A) (Y φ) = _
  rw [expect, heq, Y.inner_map_map]
  exact hmin

theorem ground_cost_identity {h : ℕ} {ψ : Vec d L} (h1 : ‖ψ‖ = 1)
    (he : expect (Z.ham U) ψ = rawH d L U h) :
    grandCost Z U h ψ = polaronR d U ^ 2 * torusSites d L *
      (hubExcess d U L h - initial d U * holeDensity d L h + (rawHub d U L 0 - rawE d U 0)) := by
  have hN : (torusSites d L : ℝ) ≠ 0 := (torusSites_pos_real d).ne'
  rw [grandCost,he,h1,hubExcess_eq_rawHub,rawHub_eq, rawH, torusE_eq]
  unfold mZero initial holeDensity
  field_simp
  ring

theorem bulk_zero_limit (d : Dim) (hu : 0 < U) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → |rawHub d U L 0 - rawE d U 0| ≤ ε := by
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  have bad (n : ℕ) : ∃ L ≥ n, IsEvenTorusSize L ∧ ε < |rawHub d U L 0 - rawE d U 0| := by
    obtain ⟨L,hn,hl⟩ := (hbad.and_eventually (eventually_ge_atTop n)).exists
    push Not at hn
    exact ⟨L,hl,hn⟩
  choose L hbig hb hε using bad
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono hbig tendsto_id
  have hl := hasLimit_rawHub d hu.le 0 ⟨le_rfl,zero_le_one⟩ L (fun _ => 0)
    (fun i => ⟨hb i,Nat.zero_le _⟩) ht (by simp [holeDensity])
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hl ε he).exists
  rw [Real.dist_eq] at hn
  exact (hε n).not_ge hn.le

/-- The charged energy excess in every rotated state along one period.
The allowed loss is per scaled volume. -/
def SectorBound (d : Dim) (D : Setup) (U p : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ P : ℕ, 0 < P ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → P ∣ L →
      ∀ Z : Potential d L, Applies D U Z →
        ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 →
          p * h - η * volume d U L ≤ grandCost Z U h ψ

def available (d : Dim) (D : Setup) (U : ℝ) :=
  ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L → ∃ Z : Potential d L, Applies D U Z

theorem available_of_circuit (h : CircuitLaw d) :
    ∃ D : Setup, ∀ᶠ U : ℝ in atTop, available d D U := by
  obtain ⟨C₀,C,hc,hu,s₀,depth,hs,h⟩ := h
  refine ⟨⟨C₀,C,s₀,depth,hc,hu,hs⟩,?_⟩
  filter_upwards [eventually_ge_atTop C] with U hU
  intro L inst hL
  obtain ⟨Y,Z,hZ,hY⟩ := h U hU L hL
  exact ⟨Z,hU,hL,hZ,Y,hY⟩

theorem test_of_sector (hu : 0 < U) (hv : available d D U) {p : ℝ}
    (h : SectorBound d D U p) :
    FiniteTest d U (initial d U + p / polaronR d U ^ 2) := by
  intro η he
  have hR := HubbardSurface.polaronR_pos d hu
  obtain ⟨P,hP,hp⟩ := h (η/2 * polaronR d U ^ 2 * polaronR d U ^ d.toNat) (by positivity)
  refine ⟨4*P,by positivity,?_⟩
  filter_upwards [hp,bulk_zero_limit d hu (half_pos he)] with L hl hb
  intro hL hd k hk
  let _ : NeZero L := ⟨even_size_ne_zero hL⟩
  obtain ⟨Z,hZ⟩ := hv L ((dvd_mul_right 4 P).trans hd)
  obtain ⟨ψ,hψ,h1,hE⟩ := transformed_trial hZ hk
  have main := hl hL ((dvd_mul_left P 4).trans hd) Z hZ k hk ψ hψ h1
  rw [ground_cost_identity h1 hE] at main
  have hN : 0 < (torusSites d L : ℝ) := torusSites_pos_real d
  have hv' : polaronR d U ^ d.toNat * volume d U L = torusSites d L := by
    unfold volume
    field_simp
  have hbulk := (abs_le.mp (hb hL)).2
  apply le_of_mul_le_mul_left _ (show 0 < polaronR d U ^ 2 * (torusSites d L : ℝ) by positivity)
  have left : polaronR d U ^ 2 * (torusSites d L : ℝ) *
      ((initial d U + p / polaronR d U ^ 2) * holeDensity d L k - η) =
      polaronR d U ^ 2 * (torusSites d L : ℝ) * (initial d U * holeDensity d L k - η) +
        p * k := by
    unfold holeDensity
    field_simp
    ring
  rw [left]
  linarith only [main,mul_le_mul_of_nonneg_left hbulk
    (show 0 ≤ polaronR d U ^ 2 * (torusSites d L : ℝ) by positivity),
    congrArg (fun x => η/2 * polaronR d U ^ 2 * x) hv']

end FromZero
