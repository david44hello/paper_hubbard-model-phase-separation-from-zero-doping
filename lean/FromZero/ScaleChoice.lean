-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Grid
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

namespace ScaleChoice

variable {s t S : ℝ}

/-- The rescaled side at level i for a sequence of integer multiples. -/
def widthAt (s : ℝ) (m : ℕ → ℕ) (i : ℕ) : ℝ := (m i : ℝ) * s

/-- The numerical data needed for the successive sides of a layout.
The sequence continues beyond the selected depth. -/
structure Multiples (s : ℝ) (m : ℕ → ℕ) : Prop where
  base : m 0 = 1
  positive : ∀ i, 0 < m i
  nested : ∀ i, m i ∣ m (i+1)
  growth : ∀ i, widthAt s m i ^ 10 ≤ widthAt s m (i+1) ∧
    widthAt s m (i+1) ≤ widthAt s m i ^ 100

/-- Round a proposed next side up to a multiple of the current side. -/
lemma round_multiple {x : ℝ} (hs : 0 < s) (hx : s ≤ x) :
    ∃ a : ℕ, 0 < a ∧ x ≤ (a : ℝ)*s ∧ (a : ℝ)*s ≤ 2*x := by
  have hp := hs.trans_le hx
  refine ⟨⌈x/s⌉₊, Nat.ceil_pos.mpr (div_pos hp hs),
    (div_le_iff₀ hs).mp (Nat.le_ceil _), ?_⟩
  have h := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (div_nonneg hp.le hs.le)) hs
  rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at h
  linarith only [h,hx]

private lemma shift_exponents (n a b : ℕ)
    (h : 2 * (11:ℕ)^a ≤ 90^b) :
    2 * (11:ℕ)^(n+a) ≤ 90^(n+b) := by
  rw [pow_add, pow_add, mul_left_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) n) h

/-- After rounding, the factor two is absorbed by the difference
between the two exponents whenever at least one step remains. -/
private lemma rounded_power {x y : ℝ} (hx : 2 ≤ x) (hy : 0 ≤ y)
    (h : y ≤ 2*x) (k : ℕ) :
    y^(11^k : ℕ) ≤ 2*x^(90^k : ℕ) := by
  cases k with
  | zero => simpa only [pow_zero,pow_one] using h
  | succ k =>
    have hx0 : 0 ≤ x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hy2 : y ≤ x^2 := by
      rw [sq]
      exact h.trans (mul_le_mul_of_nonneg_right hx hx0)
    calc
      y^(11^(k+1) : ℕ) ≤ (x^2)^(11^(k+1) : ℕ) :=
        pow_le_pow_left₀ hy hy2 _
      _ ≤ x^(90^(k+1) : ℕ) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hx1 (shift_exponents k 1 1 (by decide))
      _ ≤ 2*x^(90^(k+1) : ℕ) :=
        le_mul_of_one_le_left (pow_nonneg hx0 _) (by norm_num)

/-- Choose the first multiplier while retaining a window for the
remaining k steps. The lower endpoint allows the final factor two. -/
lemma window_step {k : ℕ} (hs : 2 ≤ s)
    (hlo : s^(11^(k+1) : ℕ) ≤ 2*t)
    (hhi : t ≤ s^(90^(k+1) : ℕ)) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ)*s ∈ Set.Icc (s^10) (s^100) ∧
      ((a : ℝ)*s)^(11^k : ℕ) ≤ 2*t ∧
      t ≤ ((a : ℝ)*s)^(90^k : ℕ) := by
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have h10 : s ≤ s^10 := le_self_pow₀ hs1 (by decide)
  have h90 : s^10 ≤ s^90 := pow_le_pow_right₀ hs1 (by decide)
  rw [pow_succ' (11:ℕ) k, pow_mul] at hlo
  rw [pow_succ' (90:ℕ) k, pow_mul] at hhi

  -- Use the smallest possible real side if it already reaches t
  -- at the upper exponent. Otherwise solve for the required side.
  have hreal : ∃ x ∈ Set.Icc (s^10) (s^90),
      t ≤ x^(90^k : ℕ) ∧ (x = s^10 ∨ x^(90^k : ℕ) = t) := by
    rcases le_total t ((s^10)^(90^k : ℕ)) with ht|ht
    · exact ⟨s^10,⟨le_rfl,h90⟩,ht,Or.inl rfl⟩
    · have hc : ContinuousOn (fun x : ℝ => x^(90^k : ℕ))
          (Set.Icc (s^10) (s^90)) :=
        (continuous_id.pow (90^k : ℕ)).continuousOn
      obtain ⟨x,hx,he⟩ := intermediate_value_Icc h90 hc ⟨ht,hhi⟩
      have he' : x^(90^k : ℕ) = t := he
      exact ⟨x,hx,he'.ge,Or.inr he'⟩

  obtain ⟨x,hx,ht,he⟩ := hreal
  have hsx := h10.trans hx.1
  have hx0 := hs0.le.trans hsx
  obtain ⟨a,ha,hl,hu⟩ := round_multiple hs0 hsx
  have hay : (a : ℝ)*s ≤ s*x :=
    hu.trans (mul_le_mul_of_nonneg_right hs hx0)
  have h100 : (a : ℝ)*s ≤ s^100 := by
    calc
      (a : ℝ)*s ≤ s*s^90 :=
        hay.trans (mul_le_mul_of_nonneg_left hx.2 hs0.le)
      _ = s^91 := (pow_succ' s 90).symm
      _ ≤ s^100 := pow_le_pow_right₀ hs1 (by decide)
  refine ⟨a,ha,⟨hx.1.trans hl,h100⟩,?_,
    ht.trans (pow_le_pow_left₀ hx0 hl _)⟩
  rcases he with he|he
  · have h11 : (a : ℝ)*s ≤ s^11 := by
      rw [pow_succ' s 10, ← he]
      exact hay
    exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hs0.le)
      h11 _).trans hlo
  · rw [← he]
    exact rounded_power (hs.trans hsx)
      (mul_nonneg (Nat.cast_nonneg _) hs0.le) hu k

/-- Adjoin a new base level to a sequence starting at side a*s. -/
private def prepend (a : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => m i * a

private lemma widthAt_prepend (s : ℝ) (a : ℕ) (m : ℕ → ℕ) (i : ℕ) :
    widthAt s (prepend a m) (i+1) = widthAt ((a : ℝ)*s) m i := by
  simp only [widthAt,prepend,Nat.cast_mul,mul_assoc]

private lemma prepend_valid {a : ℕ} {m : ℕ → ℕ} (ha : 0 < a)
    (hstep : (a : ℝ)*s ∈ Set.Icc (s^10) (s^100))
    (hm : Multiples ((a : ℝ)*s) m) :
    Multiples s (prepend a m) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i
    cases i with
    | zero => exact Nat.zero_lt_one
    | succ i => exact Nat.mul_pos (hm.positive i) ha
  · intro i
    cases i with
    | zero => exact one_dvd _
    | succ i => exact Nat.mul_dvd_mul_right (hm.nested i) a
  · intro i
    cases i with
    | zero =>
      simpa only [Set.mem_Icc,widthAt,prepend,hm.base,Nat.cast_one,one_mul]
        using hstep
    | succ i =>
      rw [widthAt_prepend s a m i, widthAt_prepend s a m (i+1)]
      exact hm.growth i

/-- Every target in the exponent window can be reached in exactly k
steps. At depth zero the window says precisely that the initial side
is in the requested interval. The existing tower supplies the tail. -/
theorem hit_window (k : ℕ) (hs : 2 ≤ s)
    (hlo : s^(11^k : ℕ) ≤ 2*t)
    (hhi : t ≤ s^(90^k : ℕ)) :
    ∃ m : ℕ → ℕ, Multiples s m ∧
      widthAt s m k ∈ Set.Icc t (2*t) := by
  induction k generalizing s with
  | zero =>
    have hp : 0 < s := by linarith
    refine ⟨tower s,⟨rfl,tower_pos hp,?_,tower_growth hs⟩,?_⟩
    · intro i
      rw [tower]
      exact dvd_mul_right _ _
    · simpa only [Set.mem_Icc,widthAt,tower,Nat.cast_one,one_mul,
        pow_zero,pow_one] using And.intro hhi hlo
  | succ k ih =>
    obtain ⟨a,ha,hstep,hl,hu⟩ := window_step (k := k) hs hlo hhi
    have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
    have hnext : 2 ≤ (a : ℝ)*s :=
      hs.trans (le_mul_of_one_le_left (by linarith : 0 ≤ s) ha')
    obtain ⟨m,hm,ht⟩ := ih (s := (a : ℝ)*s) hnext hl hu
    refine ⟨prepend a m,prepend_valid ha hstep hm,?_⟩
    rw [widthAt_prepend]
    exact ht

/-- Locate a target between consecutive powers of the lower exponent.
The prescribed lower bound on the target forces the minimum depth. -/
lemma depth_for_target {b : ℝ} {k₀ : ℕ} (hb : 1 < b)
    (ht : b^(11^k₀ : ℕ) ≤ t) :
    ∃ k ≥ k₀, b^(11^k : ℕ) ≤ t ∧ t < b^(11^(k+1) : ℕ) := by
  have ht1 : 1 ≤ t := (one_le_pow₀ hb.le).trans ht
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ht1 hb
  have hj0 : (11:ℕ)^k₀ ≤ j := by
    by_contra! h
    exact ht.not_gt (hj'.trans_le (pow_le_pow_right₀ hb.le h))
  have hj1 : 1 ≤ (j : ℝ) := by
    have h : 1 ≤ j := (one_le_pow₀ (by decide : 1 ≤ (11:ℕ))).trans hj0
    exact_mod_cast h
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hj1 (by norm_num : (1:ℝ) < 11)
  have ha : (11:ℕ)^k ≤ j := by exact_mod_cast hk
  have hc : j < (11:ℕ)^(k+1) := by exact_mod_cast hk'
  refine ⟨k,?_,(pow_le_pow_right₀ hb.le ha).trans hj,
    hj'.trans_le (pow_le_pow_right₀ hb.le hc)⟩
  by_contra! h
  exact hj0.not_gt (hc.trans_le (pow_le_pow_right₀ (by decide : 1 ≤ (11:ℕ)) h))

/-- The arbitrary-scale numerical selection. Both the threshold and,
for a given target, the depth are common to all rounded base widths.
Only the integer multipliers need to depend on the actual base width. -/
theorem uniform_choice (hS : 2 ≤ S) (k₀ : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ≥ t₀, ∃ k ≥ k₀,
      ∀ s ∈ Set.Icc S (S+1), s^(10^k : ℕ) ≤ t ∧
        ∃ m : ℕ → ℕ, Multiples s m ∧
          widthAt s m k ∈ Set.Icc t (2*t) := by
  let K := max k₀ 2
  have hp : 0 < S+1 := by linarith
  refine ⟨(S+1)^(11^K : ℕ),pow_pos hp _,?_⟩
  intro t ht
  obtain ⟨k,hk,hlo,hhi⟩ := depth_for_target (k₀ := K)
    (by linarith : 1 < S+1) ht
  have hk2 : 2 ≤ k := (le_max_right k₀ 2).trans hk
  have hov : 2 * (11:ℕ)^(k+1) ≤ 90^k := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk2
    exact shift_exponents n 3 2 (by decide)
  refine ⟨k,(le_max_left k₀ 2).trans hk,?_⟩
  intro s hs
  have hs2 := hS.trans hs.1
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hl : s^(11^k : ℕ) ≤ t :=
    (pow_le_pow_left₀ hs0 hs.2 _).trans hlo
  have hsq : S+1 ≤ s^2 := by
    rw [sq]
    linarith only [hs.1,hs1,mul_le_mul_of_nonneg_right hs2 hs0]
  refine ⟨(pow_le_pow_right₀ hs1
    (Nat.pow_le_pow_left (by decide : 10 ≤ 11) k)).trans hl,?_⟩
  apply hit_window k hs2
  · have ht0 : 0 ≤ t := (pow_nonneg hs0 _).trans hl
    exact hl.trans (le_mul_of_one_le_left ht0 (by norm_num))
  · calc
      t ≤ (S+1)^(11^(k+1) : ℕ) := hhi.le
      _ ≤ (s^2)^(11^(k+1) : ℕ) := pow_le_pow_left₀ hp.le hsq _
      _ ≤ s^(90^k : ℕ) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hs1 hov

/-- A uniform rate can be made small on the selected top side even
after multiplying by any prescribed power of that side. -/
theorem uniform_choice_with_rate {a : ℝ → ℕ → ℝ → ℝ}
    (hS : 2 ≤ S) (ha : UniformFast S a)
    (k₀ n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ≥ t₀, ∃ k ≥ k₀,
      ∀ s ∈ Set.Icc S (S+1), ∃ m : ℕ → ℕ, Multiples s m ∧
        widthAt s m k ∈ Set.Icc t (2*t) ∧
        0 ≤ a s k (widthAt s m k) ∧
        a s k (widthAt s m k) * widthAt s m k ^ n ≤ δ := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ha.2 n δ hδ)
  obtain ⟨t₀,ht₀,hchoice⟩ := uniform_choice hS (max k₀ K)
  refine ⟨t₀,ht₀,fun t ht => ?_⟩
  obtain ⟨k,hk,hwidth⟩ := hchoice t ht
  have hk₀ := (le_max_left k₀ K).trans hk
  have hkK := (le_max_right k₀ K).trans hk
  refine ⟨k,hk₀,fun s hs => ?_⟩
  obtain ⟨hl,m,hm,hw⟩ := hwidth s hs
  have hlow := hl.trans hw.1
  exact ⟨m,hm,hw,ha.1 s hs k _ hlow,hK k hkK s hs _ hlow⟩

/-- The scale choice in lattice units for Theorem 1.3. The repulsion
threshold precedes the choice of base width and minimum depth. The
base side in sites is fixed at each U before specifying the target.
The integer Q is the side of the selected top cube. -/
theorem scale_choice (d : Dim) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ S : ℝ, 2 ≤ S → ∀ k₀ : ℕ,
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ U ≥ U₀,
        ∃ q : ℕ, 0 < q ∧ (q : ℝ)/polaronR d U ∈ Set.Icc S (S+1) ∧
        ∀ t ≥ t₀, ∃ ℓ ∈ Set.Icc t (2*t), ∃ Q : ℕ, 0 < Q ∧
          ℓ * polaronR d U = Q ∧
          ∃ k ≥ k₀, ∃ m : ℕ → ℕ,
            Multiples ((q : ℝ)/polaronR d U) m ∧
            Q = m k * q ∧
            ℓ = widthAt ((q : ℝ)/polaronR d U) m k ∧
            ((q : ℝ)/polaronR d U)^(10^k : ℕ) ≤ ℓ := by
  obtain ⟨U₀,hU₀⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0:ℝ)).and (radius_large d))
  refine ⟨U₀,(hU₀ U₀ le_rfl).1,fun S hS k₀ => ?_⟩
  obtain ⟨t₀,ht₀,hchoice⟩ := uniform_choice hS k₀
  refine ⟨t₀,ht₀,fun U hU => ?_⟩
  have hr := (hU₀ U hU).2
  have hr0 := zero_lt_one.trans_le hr
  obtain ⟨q,hq,hbase⟩ := round_side hr (show 1 ≤ S by linarith)
  refine ⟨q,hq,hbase,fun t ht => ?_⟩
  obtain ⟨k,hk,hwidth⟩ := hchoice t ht
  obtain ⟨hl,m,hm,hw⟩ := hwidth _ hbase
  refine ⟨widthAt ((q : ℝ)/polaronR d U) m k,hw,
    m k*q,Nat.mul_pos (hm.positive k) hq,?_,
    k,hk,m,hm,rfl,rfl,hl.trans hw.1⟩
  rw [widthAt,mul_assoc,div_mul_cancel₀ _ hr0.ne',Nat.cast_mul]

/-- Realize any selected sequence on a compatible torus using the
prescribed product cutoff. The extra lower bound on S is the one
required for the first-level separation in `Labels.standard`. -/
theorem Multiples.layout {d : Dim} {U : ℝ} {M q k L : ℕ} [NeZero L]
    {m : ℕ → ℕ} (hm : Multiples ((q : ℝ)/polaronR d U) m)
    (hM : 20 ≤ M) (hS : 4*((M:ℝ)+4) ≤ S)
    (hb : (q : ℝ)/polaronR d U ∈ Set.Icc S (S+1))
    (hL : 4 * (m k*q) ∣ L) :
    ∃ G : Layout d L, rangeOf G M k U S ∧ Prescribed G ∧
      G.q = q ∧ G.mult = m ∧ G.sideAt G.k = m k*q ∧
      ∀ i, G.scale U i = widthAt ((q : ℝ)/polaronR d U) m i := by
  have hfit := (dvd_mul_left (m k*q) 4).trans hL
  have hqL := (dvd_mul_left q (m k)).trans hfit
  have htwo : 2*q ≤ L := by
    have hfour := Nat.le_of_dvd (NeZero.pos _) hL
    have hq := Nat.le_mul_of_pos_left q (hm.positive k)
    omega
  let _ : Encodable (ℕ × V d L) := Encodable.ofCountable _
  let G : Layout d L :=
    { q := q, k := k, M := M, mult := m, base := hm.base
      nested := hm.nested, positive := hm.positive, fits := hfit
      grid := symGrid d L q hqL htwo
      order := Encodable.encode, ordered := Encodable.encode_injective }
  have he (i : ℕ) :
      G.scale U i = widthAt ((q : ℝ)/polaronR d U) m i := by
    change ((m i*q : ℕ) : ℝ)/polaronR d U =
      (m i : ℝ)*((q : ℝ)/polaronR d U)
    rw [Nat.cast_mul,mul_div_assoc]
  have hbase : G.scale U 0 ∈ Set.Icc S (S+1) := by
    rw [he]
    simpa only [widthAt,hm.base,Nat.cast_one,one_mul] using hb
  have hstep (i : ℕ) :
      G.scale U i ^ 10 ≤ G.scale U (i+1) ∧
      G.scale U (i+1) ≤ G.scale U i ^ 100 := by
    rw [he,he]
    exact hm.growth i
  have hsep := hS.trans hbase.1
  have h1 : 1 ≤ G.scale U 0 := by
    linarith only [hsep,Nat.cast_nonneg (α := ℝ) M]
  refine ⟨G,⟨⟨(dvd_mul_right 4 _).trans hL,fun i _ => hstep i,hM,h1,?_⟩,
    rfl,rfl,hbase⟩,⟨rfl,htwo,hL⟩,rfl,rfl,rfl,he⟩
  intro _
  refine le_trans ?_ (hstep 0).1
  exact (mul_le_mul_of_nonneg_right hsep (zero_le_one.trans h1)).trans
    (by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num))

end ScaleChoice

end FromZero
