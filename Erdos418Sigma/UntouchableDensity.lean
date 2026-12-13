module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Erdos Problem 418 (`variants.sigma`): Positive Lower Density of Untouchable Numbers

Proves `Erdos418.erdos_418.variants.sigma` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/418.lean`):

  `0 < {n : ℕ | n.IsUntouchable}.lowerDensity`

using verbatim upstream definitions of `Set.partialDensity`, `Set.lowerDensity`
(`FormalConjecturesForMathlib/Data/Set/Density.lean`) and `Nat.IsUntouchable`
(`FormalConjecturesForMathlib/NumberTheory/Untouchable.lean`), with zero `Topology` or
`PSeries` imports.
-/

@[expose] public section

namespace Set

/-- Partial natural density from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Lower natural density from `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  Filter.atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Nat

/-- Untouchable numbers from `FormalConjecturesForMathlib/NumberTheory/Untouchable.lean`. -/
def IsUntouchable (m : ℕ) : Prop :=
  ¬ ∃ n : ℕ, ∑ d ∈ n.properDivisors, d = m

end Nat

end

namespace Erdos418

open scoped ArithmeticFunction.sigma

namespace SigmaProof

/-- Aliquot sum `s(n) = ∑ d ∈ n.properDivisors, d`. -/
def s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

lemma isUntouchable_iff (m : ℕ) : m.IsUntouchable ↔ ¬ ∃ n : ℕ, s n = m := Iff.rfl

lemma sigma_one_eq_s_add (n : ℕ) : σ 1 n = s n + n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, s]

/-! ### Density Bridge on `ℕ` -/

open scoped Classical in
lemma partialDensity_univ_eq (S : Set ℕ) (X : ℕ) :
    S.partialDensity Set.univ X = (((Finset.range X).filter (· ∈ S)).card : ℝ) / (X : ℝ) := by
  unfold Set.partialDensity
  have huniv : ((Set.univ : Set ℕ) ∩ Set.Iio X).ncard = X := by
    have h : (Set.univ : Set ℕ) ∩ Set.Iio X = ((Finset.range X : Finset ℕ) : Set ℕ) := by
      ext x; simp
    rw [h, Set.ncard_coe_finset, Finset.card_range]
  have hS : ((S ∩ Set.univ) ∩ Set.Iio X).ncard = ((Finset.range X).filter (· ∈ S)).card := by
    have h : (S ∩ Set.univ) ∩ Set.Iio X =
        (((Finset.range X).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_range]
      tauto
    rw [h, Set.ncard_coe_finset]
  rw [huniv, hS]

lemma partialDensity_univ_le_one (S : Set ℕ) (X : ℕ) :
    S.partialDensity Set.univ X ≤ 1 := by
  classical
  rw [partialDensity_univ_eq]
  have hle : (((Finset.range X).filter (· ∈ S)).card : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (Finset.card_filter_le (Finset.range X) (· ∈ S)).trans_eq (Finset.card_range X)
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hX)).mpr hle

lemma le_lowerDensity_of_eventually {S : Set ℕ} {c : ℝ}
    (h : ∀ᶠ X : ℕ in Filter.atTop, c ≤ S.partialDensity Set.univ X) :
    c ≤ S.lowerDensity := by
  rw [Set.lowerDensity, Filter.liminf_eq]
  apply le_csSup
  · refine ⟨1, fun a ha => ?_⟩
    rcases Filter.eventually_atTop.mp ha with ⟨N, hN⟩
    exact (hN N le_rfl).trans (partialDensity_univ_le_one S N)
  · exact h

/-! ### Odd Aliquot Parity and Composite Squares -/

lemma sum_mod_two_eq_card_mod_two {t : Finset ℕ} (hodd : ∀ d ∈ t, d % 2 = 1) :
    (∑ d ∈ t, d) % 2 = t.card % 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha1 : a % 2 = 1 := hodd a (Finset.mem_insert_self a u)
    have hu1 : (∑ d ∈ u, d) % 2 = u.card % 2 :=
      ih (fun d hd => hodd d (Finset.mem_insert_of_mem hd))
    omega

lemma nat_div_div_self {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) : n / (n / d) = d := by
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hq_pos : 0 < n / d := by
    rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
    · rw [h0, mul_zero] at hmul; exact False.elim (hn hmul.symm)
    · exact hpos
  have hdvd_q : (n / d) ∣ n := ⟨d, by rw [mul_comm, hmul]⟩
  have hmul2 : (n / (n / d)) * (n / d) = d * (n / d) := by
    rw [Nat.div_mul_cancel hdvd_q, hmul]
  exact Nat.eq_of_mul_eq_mul_right hq_pos hmul2

lemma isSquare_of_odd_of_odd_sigma {n : ℕ} (hn_odd : n % 2 = 1) (hsig_odd : (σ 1 n) % 2 = 1) :
    ∃ k : ℕ, n = k * k := by
  classical
  by_contra hnsq
  push Not at hnsq
  have hn0 : n ≠ 0 := by omega
  have hall_odd : ∀ d ∈ n.divisors, d % 2 = 1 := by
    intro d hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    rcases hdvd with ⟨q, hq⟩
    have hne0 : d % 2 ≠ 0 := by
      intro h0
      have h2 : n % 2 = 0 := by rw [hq, Nat.mul_mod, h0]; simp
      omega
    omega
  have hmod : (σ 1 n) % 2 = n.divisors.card % 2 := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact sum_mod_two_eq_card_mod_two hall_odd
  let L := n.divisors.filter (fun d => d < n / d)
  let U := n.divisors.filter (fun d => n / d < d)
  have hunion : n.divisors = L ∪ U := by
    ext d
    simp only [L, U, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hne : d ≠ n / d := fun heq => hnsq d (by rw [← hmul, ← heq])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hd, hlt⟩
      · exact Or.inr ⟨hd, hgt⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro d hdL hdU
    simp only [L, U, Finset.mem_filter] at hdL hdU
    omega
  have hLU : L ⊆ U.image (fun x => n / x) := by
    intro d hdL
    simp only [L, Finset.mem_filter] at hdL
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hdL.1
    rw [Finset.mem_image]
    refine ⟨n / d, ?_, nat_div_div_self hn0 hdvd⟩
    simp only [U, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hn0⟩, ?_⟩
    rw [nat_div_div_self hn0 hdvd]
    exact hdL.2
  have hUL : U ⊆ L.image (fun x => n / x) := by
    intro d hdU
    simp only [U, Finset.mem_filter] at hdU
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hdU.1
    rw [Finset.mem_image]
    refine ⟨n / d, ?_, nat_div_div_self hn0 hdvd⟩
    simp only [L, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hn0⟩, ?_⟩
    rw [nat_div_div_self hn0 hdvd]
    exact hdU.2
  have hle1 : L.card ≤ U.card := (Finset.card_le_card hLU).trans Finset.card_image_le
  have hle2 : U.card ≤ L.card := (Finset.card_le_card hUL).trans Finset.card_image_le
  have hcard : n.divisors.card = L.card + U.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  omega

lemma s_prime_sq {p : ℕ} (hp : p.Prime) : s (p * p) = 1 + p := by
  have h1 : σ 1 (p ^ 2) = ∑ k ∈ Finset.range 3, p ^ k :=
    ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) hp
  have h2 : σ 1 (p ^ 2) = s (p ^ 2) + p ^ 2 := sigma_one_eq_s_add (p ^ 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, sq] at h1
  rw [sq] at h2
  omega

lemma composite_sq_cube_le {k : ℕ} (hk3 : 3 ≤ k) (hnotp : ¬ k.Prime) :
    k ^ 3 ≤ s (k * k) * s (k * k) := by
  let d := k.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ k := Nat.minFac_dvd k
  have hd2 : 2 ≤ d := hd_prime.two_le
  have hmul_k : d * (k / d) = k := Nat.mul_div_cancel' hd_dvd
  have hq2 : 2 ≤ k / d := by
    rcases hq_eq : k / d with _ | _ | q
    · rw [hq_eq, mul_zero] at hmul_k; omega
    · rw [hq_eq] at hmul_k; simp only [zero_add, mul_one] at hmul_k; exact False.elim (hnotp (hmul_k ▸ hd_prime))
    · omega
  have hd_le_q : d ≤ k / d := Nat.minFac_le_of_dvd hq2 (Nat.div_dvd_of_dvd hd_dvd)
  have hdd_le : d * d ≤ k := by
    calc
      d * d ≤ d * (k / d) := Nat.mul_le_mul_left d hd_le_q
      _ = k := hmul_k
  let m := k * (k / d)
  have hm_mul : m * d = k * k := by
    dsimp only [m]
    calc
      k * (k / d) * d = k * (d * (k / d)) := by ring
      _ = k * k := by rw [hmul_k]
  have hm_mem : m ∈ (k * k).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨d, hm_mul.symm⟩, ?_⟩
    have : m * 2 ≤ m * d := Nat.mul_le_mul_left m hd2
    have hm_pos : 0 < m := Nat.mul_pos (by omega) (by omega)
    omega
  have hm_le_s : m ≤ s (k * k) :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm_mem
  have hk4 : k ^ 3 * k ≤ (m * m) * k := by
    calc
      k ^ 3 * k = (k * k) * (k * k) := by ring
      _ = (m * d) * (m * d) := by rw [← hm_mul]
      _ = (m * m) * (d * d) := by ring
      _ ≤ (m * m) * k := Nat.mul_le_mul_left (m * m) hdd_le
  have hk3_le : k ^ 3 ≤ m * m := by nlinarith
  exact hk3_le.trans (Nat.mul_le_mul hm_le_s hm_le_s)

/-! ### Even Preimages with `16 ∣ σ 1 n` and Exact Prime Divisors -/

lemma s_zero : s 0 = 0 := by
  unfold s; simp

lemma s_one : s 1 = 0 := by
  have h := sigma_one_eq_s_add 1
  have h1 : σ 1 1 = 1 := ArithmeticFunction.sigma_one 1
  omega

lemma s_two : s 2 = 1 := by
  have h := sigma_one_eq_s_add 2
  have h2 : σ 1 2 = 3 := by
    have hpow := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at hpow
    exact hpow
  omega

lemma even_lt_two_mul_of_s_lt {n X : ℕ} (heven : n % 2 = 0) (hn4 : 4 ≤ n) (hs : s n < X) :
    n < 2 * X := by
  have hmem : n / 2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨2, by omega⟩, by omega⟩
  have hle : n / 2 ≤ s n := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
  omega

lemma sigma_one_eight : σ 1 8 = 15 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 3) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h
  exact h

lemma fifteen_dvd_sigma_of_mod_sixteen_eq_eight {n : ℕ} (h : n % 16 = 8) :
    15 ∣ σ 1 n := by
  let u := n / 8
  have hmul : 8 * u = n := by omega
  have hu_odd : ¬ 2 ∣ u := by omega
  have hcop2 : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd
  have hcop8 : Nat.Coprime 8 u := by
    change Nat.Coprime (2 ^ 3) u
    exact hcop2.pow_left 3
  have hsig : σ 1 n = σ 1 8 * σ 1 u := by
    rw [← hmul]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop8
  rw [hsig, sigma_one_eight]
  exact dvd_mul_right 15 (σ 1 u)

lemma thirty_six_mul_le_s_twenty_four_mul {j : ℕ} (hj : 1 ≤ j) :
    36 * j ≤ s (24 * j) := by
  let F : Finset ℕ := {12 * j, 8 * j, 6 * j, 4 * j, 3 * j, 2 * j, j}
  have hsub : F ⊆ (24 * j).properDivisors := by
    intro d hd
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, by ring⟩, by omega⟩
    · exact ⟨⟨3, by ring⟩, by omega⟩
    · exact ⟨⟨4, by ring⟩, by omega⟩
    · exact ⟨⟨6, by ring⟩, by omega⟩
    · exact ⟨⟨8, by ring⟩, by omega⟩
    · exact ⟨⟨12, by ring⟩, by omega⟩
    · exact ⟨⟨24, by ring⟩, by omega⟩
  have hsum : ∑ d ∈ F, d = 36 * j := by
    dsimp only [F]
    rw [Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
    omega
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset hsub

lemma even_div16_preimage_bound {n X : ℕ}
    (hs_mod : s n % 240 = 216) (hs_lt : s n < X) (h16 : 16 ∣ σ 1 n) :
    n ∈ (Finset.range (X / 360 + 1)).image (fun q => 240 * q + 24) := by
  have hsig_eq : σ 1 n = s n + n := sigma_one_eq_s_add n
  have hs16 : s n % 16 = 8 := by
    rw [← Nat.mod_mod_of_dvd (s n) (by norm_num : 16 ∣ 240), hs_mod]
  have hs15 : s n % 15 = 6 := by
    rw [← Nat.mod_mod_of_dvd (s n) (by norm_num : 15 ∣ 240), hs_mod]
  have hn16 : n % 16 = 8 := by
    have hsum16 : (s n + n) % 16 = 0 := by
      rw [← hsig_eq]
      exact Nat.mod_eq_zero_of_dvd h16
    rw [Nat.add_mod, hs16] at hsum16
    have hlt16 : n % 16 < 16 := Nat.mod_lt n (by norm_num)
    omega
  have h15 : 15 ∣ σ 1 n := fifteen_dvd_sigma_of_mod_sixteen_eq_eight hn16
  have hn15 : n % 15 = 9 := by
    have hsum15 : (s n + n) % 15 = 0 := by
      rw [← hsig_eq]
      exact Nat.mod_eq_zero_of_dvd h15
    rw [Nat.add_mod, hs15] at hsum15
    have hlt15 : n % 15 < 15 := Nat.mod_lt n (by norm_num)
    omega
  have hme16 : n ≡ 24 [MOD 16] := by
    change n % 16 = 24 % 16
    rw [hn16]
  have hme15 : n ≡ 24 [MOD 15] := by
    change n % 15 = 24 % 15
    rw [hn15]
  have hme240 : n ≡ 24 [MOD 16 * 15] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 15)).mp ⟨hme16, hme15⟩
  have hn240 : n % 240 = 24 := by
    exact hme240
  let q := n / 240
  have hnq : n = 240 * q + 24 := by
    have := Nat.div_add_mod n 240
    rw [hn240] at this
    dsimp only [q]
    omega
  have h24 : n = 24 * (10 * q + 1) := by linarith
  have h36 : 36 * (10 * q + 1) ≤ s n := by
    rw [h24]
    exact thirty_six_mul_le_s_twenty_four_mul (by omega)
  have hq_lt : q < X / 360 + 1 := by
    have h360 : 360 * q < X := by linarith
    have hdiv360 := Nat.div_add_mod X 360
    have hrem360 : X % 360 < 360 := Nat.mod_lt X (by norm_num)
    linarith
  rw [Finset.mem_image]
  exact ⟨q, Finset.mem_range.mpr hq_lt, hnq.symm⟩

/-! ### Exact Prime Divisors and the 4-Block Sieve for `16 ∣ σ 1 n` -/

def exactDiv (p n : ℕ) : Prop := p ∣ n ∧ ¬ p ^ 2 ∣ n

def noHit (F : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ F, ¬ exactDiv p n

lemma sigma_one_mul_of_prime_exact {p n : ℕ} (hp : p.Prime) (h : exactDiv p n) :
    σ 1 n = (1 + p) * σ 1 (n / p) := by
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' h.1
  have hcop : p.Coprime (n / p) := by
    rw [hp.coprime_iff_not_dvd]
    intro h2
    apply h.2
    rw [sq, ← hmul]
    exact Nat.mul_dvd_mul_left p h2
  have h1 : σ 1 n = σ 1 p * σ 1 (n / p) := by
    conv_lhs => rw [← hmul]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsigp : σ 1 p = 1 + p := by
    have hpow := ArithmeticFunction.sigma_one_apply_prime_pow (p := p) (i := 1) hp
    rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hpow
    exact hpow
  rw [h1, hsigp]

lemma exactDiv_div_of_ne {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp_dvd : p ∣ n) (hq_ex : exactDiv q n) : exactDiv q (n / p) := by
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
  have hcop : q.Coprime p := (Nat.coprime_primes hq hp).mpr hne.symm
  refine ⟨?_, ?_⟩
  · have hqdvd : q ∣ p * (n / p) := hmul.symm ▸ hq_ex.1
    exact hcop.dvd_of_dvd_mul_left hqdvd
  · intro hq2
    apply hq_ex.2
    rw [← hmul]
    exact dvd_mul_of_dvd_right hq2 p

lemma two_dvd_one_add_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ (1 + p) := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact False.elim (hp2 rfl)
  · omega

lemma sixteen_dvd_sigma_of_four_hits {F₁ F₂ F₃ F₄ : Finset ℕ}
    (hodd₁ : ∀ p ∈ F₁, p.Prime ∧ p ≠ 2)
    (hodd₂ : ∀ p ∈ F₂, p.Prime ∧ p ≠ 2)
    (hodd₃ : ∀ p ∈ F₃, p.Prime ∧ p ≠ 2)
    (hodd₄ : ∀ p ∈ F₄, p.Prime ∧ p ≠ 2)
    (hd12 : Disjoint F₁ F₂) (hd13 : Disjoint F₁ F₃) (hd14 : Disjoint F₁ F₄)
    (hd23 : Disjoint F₂ F₃) (hd24 : Disjoint F₂ F₄) (hd34 : Disjoint F₃ F₄)
    {n : ℕ}
    (h1 : ¬ noHit F₁ n) (h2 : ¬ noHit F₂ n) (h3 : ¬ noHit F₃ n) (h4 : ¬ noHit F₄ n) :
    16 ∣ σ 1 n := by
  simp only [noHit, not_forall, Classical.not_not] at h1 h2 h3 h4
  obtain ⟨p₁, hp₁F, hex₁⟩ := h1
  obtain ⟨p₂, hp₂F, hex₂⟩ := h2
  obtain ⟨p₃, hp₃F, hex₃⟩ := h3
  obtain ⟨p₄, hp₄F, hex₄⟩ := h4
  have ⟨hp₁, hp₁2⟩ := hodd₁ p₁ hp₁F
  have ⟨hp₂, hp₂2⟩ := hodd₂ p₂ hp₂F
  have ⟨hp₃, hp₃2⟩ := hodd₃ p₃ hp₃F
  have ⟨hp₄, hp₄2⟩ := hodd₄ p₄ hp₄F
  have hne12 : p₁ ≠ p₂ := fun h => Finset.disjoint_left.mp hd12 hp₁F (h ▸ hp₂F)
  have hne13 : p₁ ≠ p₃ := fun h => Finset.disjoint_left.mp hd13 hp₁F (h ▸ hp₃F)
  have hne14 : p₁ ≠ p₄ := fun h => Finset.disjoint_left.mp hd14 hp₁F (h ▸ hp₄F)
  have hne23 : p₂ ≠ p₃ := fun h => Finset.disjoint_left.mp hd23 hp₂F (h ▸ hp₃F)
  have hne24 : p₂ ≠ p₄ := fun h => Finset.disjoint_left.mp hd24 hp₂F (h ▸ hp₄F)
  have hne34 : p₃ ≠ p₄ := fun h => Finset.disjoint_left.mp hd34 hp₃F (h ▸ hp₄F)
  let n₁ := n / p₁
  have hex₂' : exactDiv p₂ n₁ := exactDiv_div_of_ne hp₁ hp₂ hne12 hex₁.1 hex₂
  have hex₃' : exactDiv p₃ n₁ := exactDiv_div_of_ne hp₁ hp₃ hne13 hex₁.1 hex₃
  have hex₄' : exactDiv p₄ n₁ := exactDiv_div_of_ne hp₁ hp₄ hne14 hex₁.1 hex₄
  let n₂ := n₁ / p₂
  have hex₃'' : exactDiv p₃ n₂ := exactDiv_div_of_ne hp₂ hp₃ hne23 hex₂'.1 hex₃'
  have hex₄'' : exactDiv p₄ n₂ := exactDiv_div_of_ne hp₂ hp₄ hne24 hex₂'.1 hex₄'
  let n₃ := n₂ / p₃
  have hex₄''' : exactDiv p₄ n₃ := exactDiv_div_of_ne hp₃ hp₄ hne34 hex₃''.1 hex₄''
  have hs1 : σ 1 n = (1 + p₁) * σ 1 n₁ := sigma_one_mul_of_prime_exact hp₁ hex₁
  have hs2 : σ 1 n₁ = (1 + p₂) * σ 1 n₂ := sigma_one_mul_of_prime_exact hp₂ hex₂'
  have hs3 : σ 1 n₂ = (1 + p₃) * σ 1 n₃ := sigma_one_mul_of_prime_exact hp₃ hex₃''
  have hs4 : σ 1 n₃ = (1 + p₄) * σ 1 (n₃ / p₄) := sigma_one_mul_of_prime_exact hp₄ hex₄'''
  rcases two_dvd_one_add_odd_prime hp₁ hp₁2 with ⟨a₁, ha₁⟩
  rcases two_dvd_one_add_odd_prime hp₂ hp₂2 with ⟨a₂, ha₂⟩
  rcases two_dvd_one_add_odd_prime hp₃ hp₃2 with ⟨a₃, ha₃⟩
  rcases two_dvd_one_add_odd_prime hp₄ hp₄2 with ⟨a₄, ha₄⟩
  rw [hs1, hs2, hs3, hs4, ha₁, ha₂, ha₃, ha₄]
  refine ⟨a₁ * a₂ * a₃ * a₄ * σ 1 (n₃ / p₄), ?_⟩
  ring

/-! ### CRT Periodic Upper Bounds for `noHit F` -/

lemma exactDiv_mod_sq (p n : ℕ) : exactDiv p (n % (p ^ 2)) ↔ exactDiv p n := by
  unfold exactDiv
  have h1 : p ∣ n % (p ^ 2) ↔ p ∣ n := Nat.dvd_mod_iff ⟨p, sq p⟩
  have h2 : p ^ 2 ∣ n % (p ^ 2) ↔ p ^ 2 ∣ n := Nat.dvd_mod_iff (dvd_refl (p ^ 2))
  rw [h1, h2]

open scoped Classical in
lemma card_not_exactDiv_le {p : ℕ} (hp : p.Prime) :
    (((Finset.range (p ^ 2)).filter (fun r => ¬ exactDiv p r)).card : ℝ) ≤
      (p : ℝ) ^ 2 * (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  have hp_pos : 0 < p := hp.pos
  have hinj : Set.InjOn (fun k => p * k) (Finset.Ico 1 p) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsub : (Finset.Ico 1 p).image (fun k => p * k) ⊆
      (Finset.range (p ^ 2)).filter (exactDiv p) := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, dvd_mul_right p k, ?_⟩
    · rw [sq]; exact Nat.mul_lt_mul_of_pos_left hk.2 hp_pos
    · intro hsq
      rw [sq] at hsq
      have hdvd : p ∣ k := Nat.dvd_of_mul_dvd_mul_left hp_pos hsq
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk.2 hdvd
  have hge : p - 1 ≤ ((Finset.range (p ^ 2)).filter (exactDiv p)).card := by
    have hc1 : ((Finset.Ico 1 p).image (fun k => p * k)).card = p - 1 := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    rw [← hc1]
    exact Finset.card_le_card hsub
  have htot : ((Finset.range (p ^ 2)).filter (exactDiv p)).card +
      ((Finset.range (p ^ 2)).filter (fun r => ¬ exactDiv p r)).card = p ^ 2 := by
    simpa [Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range (p ^ 2)) (exactDiv p)
  have hnat : ((Finset.range (p ^ 2)).filter (fun r => ¬ exactDiv p r)).card ≤ p ^ 2 - (p - 1) := by
    omega
  have hp_le_sq : p - 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hp1 : 1 ≤ p := hp.one_le
  have hcast : (((Finset.range (p ^ 2)).filter (fun r => ¬ exactDiv p r)).card : ℝ) ≤
      (p : ℝ) ^ 2 - ((p : ℝ) - 1) := by
    have h1 : ((p ^ 2 - (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ 2 - ((p : ℝ) - 1) := by
      rw [Nat.cast_sub hp_le_sq, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
    rw [← h1]
    exact_mod_cast hnat
  have hp_ne : (p : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  have heq : (p : ℝ) ^ 2 - ((p : ℝ) - 1) = (p : ℝ) ^ 2 * (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    field_simp [hp_ne]
  linarith

open scoped Classical in
lemma crt_card_filter_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (P Q : ℕ → Prop) (hP : ∀ x, P (x % m) ↔ P x) (hQ : ∀ x, Q (x % n) ↔ Q x) :
    ((Finset.range (m * n)).filter (fun x => P x ∧ Q x)).card ≤
      ((Finset.range m).filter P).card * ((Finset.range n).filter Q).card := by
  let S := (Finset.range (m * n)).filter (fun x => P x ∧ Q x)
  let φ : ℕ → ℕ × ℕ := fun x => (x % m, x % n)
  have hinj : Set.InjOn φ S := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    have h1 : x ≡ y [MOD m] := Prod.mk.inj hxy |>.1
    have h2 : x ≡ y [MOD n] := Prod.mk.inj hxy |>.2
    have hmn : x ≡ y [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    change x % (m * n) = y % (m * n) at hmn
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmn
  have hsub : S.image φ ⊆ ((Finset.range m).filter P) ×ˢ ((Finset.range n).filter Q) := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    simp only [S, Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt x hm, (hP x).mpr hx.2.1⟩, ⟨Nat.mod_lt x hn, (hQ x).mpr hx.2.2⟩⟩
  calc
    S.card = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (((Finset.range m).filter P) ×ˢ ((Finset.range n).filter Q)).card := Finset.card_le_card hsub
    _ = ((Finset.range m).filter P).card * ((Finset.range n).filter Q).card := Finset.card_product _ _

lemma noHit_periodic {F : Finset ℕ} :
    ∀ x, noHit F (x % (∏ p ∈ F, p ^ 2)) ↔ noHit F x := by
  intro x
  unfold noHit
  refine forall₂_congr fun p hp => not_congr ?_
  have hdvd : p ^ 2 ∣ ∏ q ∈ F, q ^ 2 := Finset.dvd_prod_of_mem (fun q => q ^ 2) hp
  have hmod : (x % ∏ q ∈ F, q ^ 2) % (p ^ 2) = x % (p ^ 2) := Nat.mod_mod_of_dvd x hdvd
  rw [← exactDiv_mod_sq p (x % ∏ q ∈ F, q ^ 2), hmod, exactDiv_mod_sq]

open scoped Classical in
lemma card_noHit_prod_le {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    (((Finset.range (∏ p ∈ F, p ^ 2)).filter (noHit F)).card : ℝ) ≤
      ((∏ p ∈ F, p ^ 2 : ℕ) : ℝ) * ∏ p ∈ F, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.cast_one, mul_one, Finset.range_one]
    exact_mod_cast (Finset.card_filter_le ({0} : Finset ℕ) (noHit ∅)).trans_eq (Finset.card_singleton 0)
  | @insert a t ha ih =>
    have ha_p : a.Prime := hF a (Finset.mem_insert_self a t)
    have ht_p : ∀ p ∈ t, p.Prime := fun p hp => hF p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hQa_pos : 0 < a ^ 2 := pow_pos ha_p.pos 2
    have hQt_pos : 0 < ∏ p ∈ t, p ^ 2 :=
      Finset.prod_pos fun p hp => pow_pos (ht_p p hp).pos 2
    have hcop : (a ^ 2).Coprime (∏ p ∈ t, p ^ 2) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact ((Nat.coprime_primes ha_p (ht_p p hp)).mpr hne).pow 2 2
    have heq_filt : (Finset.range (a ^ 2 * ∏ p ∈ t, p ^ 2)).filter (noHit (insert a t)) =
        (Finset.range (a ^ 2 * ∏ p ∈ t, p ^ 2)).filter (fun x => ¬ exactDiv a x ∧ noHit t x) := by
      refine Finset.filter_congr fun x _ => ?_
      simp only [noHit, Finset.forall_mem_insert]
    rw [heq_filt]
    have hcrt := crt_card_filter_mul_le hQa_pos hQt_pos hcop
      (fun x => ¬ exactDiv a x) (noHit t)
      (fun x => not_congr (exactDiv_mod_sq a x)) noHit_periodic
    have hcrt_r : (((Finset.range (a ^ 2 * ∏ p ∈ t, p ^ 2)).filter
        (fun x => ¬ exactDiv a x ∧ noHit t x)).card : ℝ) ≤
        (((Finset.range (a ^ 2)).filter (fun x => ¬ exactDiv a x)).card : ℝ) *
        (((Finset.range (∏ p ∈ t, p ^ 2)).filter (noHit t)).card : ℝ) := by
      have hnat : ((Finset.range (a ^ 2 * ∏ p ∈ t, p ^ 2)).filter (fun x => ¬ exactDiv a x ∧ noHit t x)).card ≤
          ((Finset.range (a ^ 2)).filter (fun x => ¬ exactDiv a x)).card *
          ((Finset.range (∏ p ∈ t, p ^ 2)).filter (noHit t)).card := by convert hcrt
      exact_mod_cast hnat
    have h1 := card_not_exactDiv_le ha_p
    have h2 := ih ht_p
    have hmul : (((Finset.range (a ^ 2)).filter (fun x => ¬ exactDiv a x)).card : ℝ) *
        (((Finset.range (∏ p ∈ t, p ^ 2)).filter (noHit t)).card : ℝ) ≤
        ((a : ℝ) ^ 2 * (1 - ((a : ℝ) - 1) / (a : ℝ) ^ 2)) *
        (((∏ p ∈ t, p ^ 2 : ℕ) : ℝ) * ∏ p ∈ t, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)) :=
      mul_le_mul h1 h2 (Nat.cast_nonneg _)
        (le_trans (Nat.cast_nonneg _) h1)
    calc
      (((Finset.range (a ^ 2 * ∏ p ∈ t, p ^ 2)).filter
          (fun x => ¬ exactDiv a x ∧ noHit t x)).card : ℝ)
          ≤ (((Finset.range (a ^ 2)).filter (fun x => ¬ exactDiv a x)).card : ℝ) *
            (((Finset.range (∏ p ∈ t, p ^ 2)).filter (noHit t)).card : ℝ) := hcrt_r
      _ ≤ ((a : ℝ) ^ 2 * (1 - ((a : ℝ) - 1) / (a : ℝ) ^ 2)) *
            (((∏ p ∈ t, p ^ 2 : ℕ) : ℝ) * ∏ p ∈ t, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)) := hmul
      _ = ((a ^ 2 * ∏ p ∈ t, p ^ 2 : ℕ) : ℝ) *
            ((1 - ((a : ℝ) - 1) / (a : ℝ) ^ 2) *
              ∏ p ∈ t, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)) := by
          rw [Nat.cast_mul, Nat.cast_pow]
          ring

open scoped Classical in
lemma card_filter_periodic_le {Q : ℕ} (hQ : 0 < Q) (P : ℕ → Prop)
    (hP : ∀ x, P (x % Q) ↔ P x) (Y : ℕ) :
    ((Finset.range Y).filter P).card ≤ (Y / Q + 1) * ((Finset.range Q).filter P).card := by
  let m := Y / Q + 1
  let S := (Finset.range Y).filter P
  let ψ : ℕ → ℕ × ℕ := fun x => (x / Q, x % Q)
  have hinj : Set.InjOn ψ S := by
    intro x _ y _ hxy
    have h1 : x / Q = y / Q := Prod.mk.inj hxy |>.1
    have h2 : x % Q = y % Q := Prod.mk.inj hxy |>.2
    have hx_eq := Nat.div_add_mod x Q
    have hy_eq := Nat.div_add_mod y Q
    rw [← hx_eq, ← hy_eq, h1, h2]
  have hsub : S.image ψ ⊆ (Finset.range m) ×ˢ ((Finset.range Q).filter P) := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    simp only [S, Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    have hdiv_le : x / Q ≤ Y / Q := Nat.div_le_div_right (le_of_lt hx.1)
    exact ⟨Nat.lt_succ_of_le hdiv_le, Nat.mod_lt x hQ, (hP x).mpr hx.2⟩
  calc
    S.card = (S.image ψ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range m) ×ˢ ((Finset.range Q).filter P)).card := Finset.card_le_card hsub
    _ = m * ((Finset.range Q).filter P).card := by rw [Finset.card_product, Finset.card_range]

/-! ### Elementary Erdos Smooth-Number Divergence of Prime Reciprocals -/

lemma nat_cast_div_le_real (N n : ℕ) : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
    exact_mod_cast Nat.div_mul_le_self N n

lemma roughNumbersUpTo_card_le_real (N k : ℕ) :
    ((N.roughNumbersUpTo k).card : ℝ) ≤
      (N : ℝ) * ∑ p ∈ N.succ.primesBelow \ k.primesBelow, (1 : ℝ) / (p : ℝ) := by
  rw [Finset.mul_sum]
  have h1 : ((N.roughNumbersUpTo k).card : ℝ) ≤
      ∑ p ∈ N.succ.primesBelow \ k.primesBelow, ((N / p : ℕ) : ℝ) := by
    exact_mod_cast Nat.roughNumbersUpTo_card_le N k
  refine h1.trans (Finset.sum_le_sum fun p _ => ?_)
  rw [mul_one_div]
  exact nat_cast_div_le_real N p

def stepK (k : ℕ) : ℕ := (4 ^ (k.primesBelow.card + 1)).succ

lemma one_half_le_sum_stepK (k : ℕ) :
    (1 : ℝ) / 2 ≤ ∑ p ∈ (stepK k).primesBelow \ k.primesBelow, (1 : ℝ) / (p : ℝ) := by
  let m : ℕ := 2 ^ k.primesBelow.card
  let N₀ : ℕ := 2 * m ^ 2
  have hstep : stepK k = (2 * N₀).succ := by
    dsimp only [stepK, N₀, m]
    congr 1
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul]
    ring
  rw [hstep]
  let S : ℝ := ∑ p ∈ (2 * N₀).succ.primesBelow \ k.primesBelow, (1 : ℝ) / (p : ℝ)
  change (1 : ℝ) / 2 ≤ S
  have hm_pos : 0 < m := pow_pos (by norm_num) _
  have hN0_pos : 0 < 2 * N₀ := by dsimp only [N₀]; positivity
  have hpart : (2 * N₀ : ℝ) ≤
      (m : ℝ) * (((2 * N₀).sqrt : ℕ) : ℝ) + (2 * N₀ : ℝ) * S := by
    have h1 : ((2 * N₀).smoothNumbersUpTo k).card + ((2 * N₀).roughNumbersUpTo k).card = 2 * N₀ :=
      (2 * N₀).smoothNumbersUpTo_card_add_roughNumbersUpTo_card k
    have h2 : ((2 * N₀).smoothNumbersUpTo k).card ≤ m * (2 * N₀).sqrt :=
      (2 * N₀).smoothNumbersUpTo_card_le k
    have h3 : (((2 * N₀).roughNumbersUpTo k).card : ℝ) ≤ (2 * N₀ : ℝ) * S := by
      simpa only [S, Nat.cast_mul, Nat.cast_ofNat] using roughNumbersUpTo_card_le_real (2 * N₀) k
    have h1r : (((2 * N₀).smoothNumbersUpTo k).card : ℝ) +
        (((2 * N₀).roughNumbersUpTo k).card : ℝ) = (2 * N₀ : ℝ) := by exact_mod_cast h1
    have h2r : (((2 * N₀).smoothNumbersUpTo k).card : ℝ) ≤
        (m : ℝ) * (((2 * N₀).sqrt : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hsqrt : (2 * N₀).sqrt = 2 * m := by
    dsimp only [N₀]
    have hsq : 2 * (2 * m ^ 2) = (2 * m) ^ 2 := by ring
    rw [hsq, Nat.sqrt_eq']
  have h2m_cast : (((2 * m : ℕ)) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [hsqrt, h2m_cast] at hpart
  have hN0_eq : (N₀ : ℝ) = 2 * (m : ℝ) ^ 2 := by
    change ((2 * m ^ 2 : ℕ) : ℝ) = 2 * (m : ℝ) ^ 2
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hN0_eq] at hpart
  have hm_r_pos : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hm_pos) 2
  nlinarith

lemma le_stepK (k : ℕ) : k ≤ stepK k := by
  by_contra hlt
  push Not at hlt
  have hsub : (stepK k).primesBelow ⊆ k.primesBelow := Nat.primesBelow_mono (le_of_lt hlt)
  have hemp : (stepK k).primesBelow \ k.primesBelow = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
  have hhalf := one_half_le_sum_stepK k
  rw [hemp, Finset.sum_empty] at hhalf
  linarith

def iterStepK (k₀ : ℕ) : ℕ → ℕ
  | 0 => k₀
  | t + 1 => stepK (iterStepK k₀ t)

lemma k₀_le_iterStepK (k₀ : ℕ) : ∀ t : ℕ, k₀ ≤ iterStepK k₀ t
  | 0 => le_rfl
  | t + 1 => (k₀_le_iterStepK k₀ t).trans (le_stepK _)

lemma iterStepK_sum_ge (k₀ : ℕ) :
    ∀ t : ℕ, (t : ℝ) * ((1 : ℝ) / 2) ≤
      ∑ p ∈ (iterStepK k₀ t).primesBelow \ k₀.primesBelow, (1 : ℝ) / (p : ℝ)
  | 0 => by simp [iterStepK]
  | t + 1 => by
    have hsub1 : k₀.primesBelow ⊆ (iterStepK k₀ t).primesBelow :=
      Nat.primesBelow_mono (k₀_le_iterStepK k₀ t)
    have hsub2 : (iterStepK k₀ t).primesBelow ⊆ (iterStepK k₀ (t + 1)).primesBelow :=
      Nat.primesBelow_mono (le_stepK _)
    have hunion : (iterStepK k₀ (t + 1)).primesBelow \ k₀.primesBelow =
        ((iterStepK k₀ t).primesBelow \ k₀.primesBelow) ∪
        ((iterStepK k₀ (t + 1)).primesBelow \ (iterStepK k₀ t).primesBelow) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hp
        by_cases hpt : p ∈ (iterStepK k₀ t).primesBelow
        · exact Or.inl ⟨hpt, hp.2⟩
        · exact Or.inr ⟨hp.1, hpt⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨hsub2 h1, h2⟩
        · exact ⟨h1, fun hk0 => h2 (hsub1 hk0)⟩
    have hdisj : Disjoint ((iterStepK k₀ t).primesBelow \ k₀.primesBelow)
        ((iterStepK k₀ (t + 1)).primesBelow \ (iterStepK k₀ t).primesBelow) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_sdiff] at hp1 hp2
      exact hp2.2 hp1.1
    rw [hunion, Finset.sum_union hdisj]
    have ih := iterStepK_sum_ge k₀ t
    have hstep : (1 : ℝ) / 2 ≤
        ∑ p ∈ (iterStepK k₀ (t + 1)).primesBelow \ (iterStepK k₀ t).primesBelow,
          (1 : ℝ) / (p : ℝ) :=
      one_half_le_sum_stepK (iterStepK k₀ t)
    push_cast
    linarith

lemma prod_one_sub_mul_one_add_sum_le_one {α : Type*} (F : Finset α) (x : α → ℝ)
    (hx0 : ∀ a ∈ F, 0 ≤ x a) (hx1 : ∀ a ∈ F, x a ≤ 1) :
    (∏ a ∈ F, (1 - x a)) * (1 + ∑ a ∈ F, x a) ≤ 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hxa0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have hxa1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a t)
    have hP0 : 0 ≤ ∏ b ∈ t, (1 - x b) :=
      Finset.prod_nonneg fun b hb => sub_nonneg.mpr (hx1 b (Finset.mem_insert_of_mem hb))
    have hS0 : 0 ≤ ∑ b ∈ t, x b :=
      Finset.sum_nonneg fun b hb => hx0 b (Finset.mem_insert_of_mem hb)
    have ih' : (∏ b ∈ t, (1 - x b)) * (1 + ∑ b ∈ t, x b) ≤ 1 :=
      ih (fun b hb => hx0 b (Finset.mem_insert_of_mem hb))
         (fun b hb => hx1 b (Finset.mem_insert_of_mem hb))
    have hstep : (1 - x a) * (1 + (x a + ∑ b ∈ t, x b)) ≤ 1 + ∑ b ∈ t, x b := by
      nlinarith
    calc
      ((1 - x a) * ∏ b ∈ t, (1 - x b)) * (1 + (x a + ∑ b ∈ t, x b))
          = (∏ b ∈ t, (1 - x b)) * ((1 - x a) * (1 + (x a + ∑ b ∈ t, x b))) := by ring
      _ ≤ (∏ b ∈ t, (1 - x b)) * (1 + ∑ b ∈ t, x b) :=
          mul_le_mul_of_nonneg_left hstep hP0
      _ ≤ 1 := ih'

lemma exists_disjoint_odd_prime_block (B : Finset ℕ) :
    ∃ F : Finset ℕ,
      Disjoint F B ∧
      (∀ p ∈ F, p.Prime ∧ p ≠ 2) ∧
      ∏ p ∈ F, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) ≤ (1 : ℝ) / 24000 := by
  let k₀ : ℕ := B.sup id + 3
  let F : Finset ℕ := (iterStepK k₀ 96000).primesBelow \ k₀.primesBelow
  have hF_ge : ∀ p ∈ F, p.Prime ∧ k₀ ≤ p := by
    intro p hpF
    rw [Finset.mem_sdiff] at hpF
    have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hpF.1
    have hnot_lt : ¬ p < k₀ := fun hlt => hpF.2 (Nat.mem_primesBelow.mpr ⟨hlt, hp_prime⟩)
    exact ⟨hp_prime, Nat.le_of_not_lt hnot_lt⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro p hpF hpB
    have hk0_le : k₀ ≤ p := (hF_ge p hpF).2
    have hp_le_sup : p ≤ B.sup id := Finset.le_sup (f := id) hpB
    dsimp only [k₀] at hk0_le
    omega
  · intro p hpF
    have ⟨hp_prime, hk0_le⟩ := hF_ge p hpF
    dsimp only [k₀] at hk0_le
    exact ⟨hp_prime, by omega⟩
  · have h48 : (48000 : ℝ) = ((96000 : ℕ) : ℝ) * ((1 : ℝ) / 2) := by norm_num
    have hsum_recip : (48000 : ℝ) ≤ ∑ p ∈ F, (1 : ℝ) / (p : ℝ) := by
      rw [h48]
      exact iterStepK_sum_ge k₀ 96000
    have hterm : ∀ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ 2 * (((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
      intro p hpF
      have hk0_le : k₀ ≤ p := (hF_ge p hpF).2
      have hp3 : 3 ≤ p := by dsimp only [k₀] at hk0_le; omega
      have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_iff₀ hp_pos]
      have : 2 * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * (p : ℝ) = (2 * (p : ℝ) - 2) / (p : ℝ) := by
        field_simp [ne_of_gt hp_pos]
      rw [this, le_div_iff₀ hp_pos]
      linarith
    have hsum_le : ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤
        2 * ∑ p ∈ F, ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hS_big : (24000 : ℝ) ≤ ∑ p ∈ F, ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by linarith
    have hx0 : ∀ p ∈ F, 0 ≤ ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
      intro p hpF
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hF_ge p hpF).1.two_le
      exact div_nonneg (by linarith) (by positivity)
    have hx1 : ∀ p ∈ F, ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤ 1 := by
      intro p hpF
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hF_ge p hpF).1.two_le
      rw [div_le_one (by positivity)]
      nlinarith
    have hprod := prod_one_sub_mul_one_add_sum_le_one F
      (fun p => ((p : ℝ) - 1) / (p : ℝ) ^ 2) hx0 hx1
    have hP_nonneg : 0 ≤ ∏ p ∈ F, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) :=
      Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hx1 p hp)
    have h24000 : (∏ p ∈ F, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)) * 24000 ≤ 1 := by
      calc
        (∏ p ∈ F, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)) * 24000 ≤
            (∏ p ∈ F, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)) *
            (1 + ∑ p ∈ F, ((p : ℝ) - 1) / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hP_nonneg
        _ ≤ 1 := hprod
    linarith

open scoped Classical in
lemma card_noHit_two_mul_le {F : Finset ℕ}
    (hodd : ∀ p ∈ F, p.Prime ∧ p ≠ 2)
    (hprod : ∏ p ∈ F, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) ≤ (1 : ℝ) / 24000)
    (X : ℕ) :
    (((Finset.range (2 * X)).filter (noHit F)).card : ℝ) ≤
      (X : ℝ) / 12000 + ((∏ p ∈ F, p ^ 2 : ℕ) : ℝ) := by
  let Q : ℕ := ∏ p ∈ F, p ^ 2
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hodd p hp).1
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hFp p hp).pos 2
  have hper := card_filter_periodic_le hQ_pos (noHit F) noHit_periodic (2 * X)
  have hper_r : (((Finset.range (2 * X)).filter (noHit F)).card : ℝ) ≤
      (((2 * X) / Q : ℕ) + 1 : ℝ) * (((Finset.range Q).filter (noHit F)).card : ℝ) := by
    exact_mod_cast hper
  have hdiv_le : (((2 * X) / Q : ℕ) : ℝ) * (Q : ℝ) ≤ 2 * (X : ℝ) := by
    have hnat : ((2 * X) / Q) * Q ≤ 2 * X := Nat.div_mul_le_self (2 * X) Q
    exact_mod_cast hnat
  have hc_le_Q : (((Finset.range Q).filter (noHit F)).card : ℝ) ≤ (Q : ℝ) := by
    have hnat : ((Finset.range Q).filter (noHit F)).card ≤ Q :=
      (Finset.card_filter_le (Finset.range Q) (noHit F)).trans_eq (Finset.card_range Q)
    exact_mod_cast hnat
  have hc_prod : (((Finset.range Q).filter (noHit F)).card : ℝ) ≤ (Q : ℝ) * ((1 : ℝ) / 24000) := by
    calc
      (((Finset.range Q).filter (noHit F)).card : ℝ) ≤
          (Q : ℝ) * ∏ p ∈ F, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := card_noHit_prod_le hFp
      _ ≤ (Q : ℝ) * ((1 : ℝ) / 24000) :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg Q)
  have h1 : (((2 * X) / Q : ℕ) : ℝ) * (((Finset.range Q).filter (noHit F)).card : ℝ) ≤
      (X : ℝ) / 12000 := by
    calc
      (((2 * X) / Q : ℕ) : ℝ) * (((Finset.range Q).filter (noHit F)).card : ℝ) ≤
          (((2 * X) / Q : ℕ) : ℝ) * ((Q : ℝ) * ((1 : ℝ) / 24000)) :=
        mul_le_mul_of_nonneg_left hc_prod (Nat.cast_nonneg _)
      _ = ((((2 * X) / Q : ℕ) : ℝ) * (Q : ℝ)) * ((1 : ℝ) / 24000) := by ring
      _ ≤ (2 * (X : ℝ)) * ((1 : ℝ) / 24000) :=
        mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = (X : ℝ) / 12000 := by ring
  linarith

/-! ### Putting All Preimage Bounds Together -/

open scoped Classical in
lemma target_prog_card_ge (X : ℕ) (hX : 480 ≤ X) :
    X / 240 - 2 ≤ ((Finset.range X).filter (fun m => m % 240 = 216)).card := by
  let M := X / 240 - 2
  have hinj : Set.InjOn (fun q => 240 * q + 216) (Finset.range M) := by
    intro a _ b _ h; dsimp only at h; omega
  have hsub : (Finset.range M).image (fun q => 240 * q + 216) ⊆
      (Finset.range X).filter (fun m => m % 240 = 216) := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    rw [Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_range]
    have hM : q + 3 ≤ X / 240 := by
      dsimp only [M] at hq
      have hX2 : 2 ≤ X / 240 := by omega
      omega
    have hmul240 : 240 * (q + 3) ≤ X :=
      (Nat.mul_le_mul_left 240 hM).trans (Nat.mul_div_le X 240)
    have hmod240 : (240 * q + 216) % 240 = 216 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by norm_num)]
    exact ⟨by linarith, hmod240⟩
  calc
    M = ((Finset.range M).image (fun q => 240 * q + 216)).card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ ((Finset.range X).filter (fun m => m % 240 = 216)).card := Finset.card_le_card hsub

open scoped Classical in
lemma preimage_classification {F₁ F₂ F₃ F₄ : Finset ℕ}
    (hodd₁ : ∀ p ∈ F₁, p.Prime ∧ p ≠ 2)
    (hodd₂ : ∀ p ∈ F₂, p.Prime ∧ p ≠ 2)
    (hodd₃ : ∀ p ∈ F₃, p.Prime ∧ p ≠ 2)
    (hodd₄ : ∀ p ∈ F₄, p.Prime ∧ p ≠ 2)
    (hd12 : Disjoint F₁ F₂) (hd13 : Disjoint F₁ F₃) (hd14 : Disjoint F₁ F₄)
    (hd23 : Disjoint F₂ F₃) (hd24 : Disjoint F₂ F₄) (hd34 : Disjoint F₃ F₄)
    {X n : ℕ} (hX : 23887872000 < X)
    (hs_lt : s n < X) (hs_mod : s n % 240 = 216) :
    n ∈ (Finset.range (X / 2880 + 1)).image (fun k => k * k) ∪
        (Finset.range (X / 360 + 1)).image (fun q => 240 * q + 24) ∪
        ((Finset.range (2 * X)).filter (noHit F₁)) ∪
        ((Finset.range (2 * X)).filter (noHit F₂)) ∪
        ((Finset.range (2 * X)).filter (noHit F₃)) ∪
        ((Finset.range (2 * X)).filter (noHit F₄)) := by
  classical
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · have hn0 : n ≠ 0 := by intro rfl; rw [s_zero] at hs_mod; norm_num at hs_mod
    have hn2 : n ≠ 2 := by intro rfl; rw [s_two] at hs_mod; norm_num at hs_mod
    have hn4 : 4 ≤ n := by omega
    have hlt2X : n < 2 * X := even_lt_two_mul_of_s_lt heven hn4 hs_lt
    by_cases h16 : 16 ∣ σ 1 n
    · have hmem := even_div16_preimage_bound hs_mod hs_lt h16
      simp only [Finset.mem_union]
      tauto
    · by_contra hnot
      simp only [Finset.mem_union] at hnot
      push Not at hnot
      have h1 : ¬ noHit F₁ n := fun h => hnot.1.1.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2X, h⟩)
      have h2 : ¬ noHit F₂ n := fun h => hnot.1.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2X, h⟩)
      have h3 : ¬ noHit F₃ n := fun h => hnot.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2X, h⟩)
      have h4 : ¬ noHit F₄ n := fun h => hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2X, h⟩)
      exact h16 (sixteen_dvd_sigma_of_four_hits hodd₁ hodd₂ hodd₃ hodd₄
        hd12 hd13 hd14 hd23 hd24 hd34 h1 h2 h3 h4)
  · have hsig_eq : σ 1 n = s n + n := sigma_one_eq_s_add n
    have hs2 : s n % 2 = 0 := by
      rw [← Nat.mod_mod_of_dvd (s n) (by norm_num : 2 ∣ 240), hs_mod]
    have hsig_odd : (σ 1 n) % 2 = 1 := by
      rw [hsig_eq, Nat.add_mod, hs2, hodd]
    obtain ⟨k, rfl⟩ := isSquare_of_odd_of_odd_sigma hodd hsig_odd
    have hk0 : k ≠ 0 := by intro rfl; rw [mul_zero, s_zero] at hs_mod; norm_num at hs_mod
    have hk1 : k ≠ 1 := by intro rfl; rw [mul_one, s_one] at hs_mod; norm_num at hs_mod
    have hk2 : k ≠ 2 := by intro rfl; norm_num at hodd
    have hk3 : 3 ≤ k := by omega
    have hnotp : ¬ k.Prime := by
      intro hkp
      have hsp : s (k * k) = 1 + k := s_prime_sq hkp
      have hk5_mod : (1 + k) % 5 = 1 := by
        rw [← hsp, ← Nat.mod_mod_of_dvd (s (k * k)) (by norm_num : 5 ∣ 240), hs_mod]
      have h5 : 5 ∣ k := by
        have hlt5 : k % 5 < 5 := Nat.mod_lt k (by norm_num)
        rw [Nat.add_mod] at hk5_mod
        have hk05 : k % 5 = 0 := by omega
        exact Nat.dvd_of_mod_eq_zero hk05
      rcases (Nat.dvd_prime hkp).mp h5 with h51 | h5k
      · norm_num at h51
      · subst h5k; rw [hsp] at hs_mod; norm_num at hs_mod
    have hcube : k ^ 3 ≤ s (k * k) * s (k * k) := composite_sq_cube_le hk3 hnotp
    have hsq_lt : s (k * k) * s (k * k) < X * X := by nlinarith
    have hk_lt : k < X / 2880 + 1 := by
      by_contra hk_ge
      have hk_ge' : X / 2880 + 1 ≤ k := Nat.le_of_not_lt hk_ge
      have hdiv := Nat.div_add_mod X 2880
      have hrem : X % 2880 < 2880 := Nat.mod_lt X (by norm_num)
      have h1 : X < 2880 * k := by linarith
      have h2 : X ^ 3 < (2880 * k) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
      have hC3 : 2880 ^ 3 = 23887872000 := by norm_num
      have hX_pow : 2880 ^ 3 < X := by rw [hC3]; exact hX
      have h3 : 2880 ^ 3 * (X * X) < X ^ 3 := by
        calc
          2880 ^ 3 * (X * X) < X * (X * X) :=
            Nat.mul_lt_mul_of_pos_right hX_pow (by positivity)
          _ = X ^ 3 := by ring
      have h4 : 2880 ^ 3 * (X * X) < 2880 ^ 3 * k ^ 3 := by
        calc
          2880 ^ 3 * (X * X) < X ^ 3 := h3
          _ < (2880 * k) ^ 3 := h2
          _ = 2880 ^ 3 * k ^ 3 := by ring
      nlinarith
    have hmem : k * k ∈ (Finset.range (X / 2880 + 1)).image (fun k => k * k) :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩
    simp only [Finset.mem_union]
    tauto

theorem one_div_two_thousand_le_lowerDensity :
    (1 : ℝ) / 2000 ≤ {n : ℕ | n.IsUntouchable}.lowerDensity := by
  classical
  obtain ⟨F₁, _, hodd₁, hprod₁⟩ := exists_disjoint_odd_prime_block ∅
  obtain ⟨F₂, hd21, hodd₂, hprod₂⟩ := exists_disjoint_odd_prime_block F₁
  obtain ⟨F₃, hd3_12, hodd₃, hprod₃⟩ := exists_disjoint_odd_prime_block (F₁ ∪ F₂)
  obtain ⟨F₄, hd4_123, hodd₄, hprod₄⟩ := exists_disjoint_odd_prime_block (F₁ ∪ F₂ ∪ F₃)
  have hd12 : Disjoint F₁ F₂ := hd21.symm
  have hd13 : Disjoint F₁ F₃ :=
    (Disjoint.mono_right Finset.subset_union_left hd3_12).symm
  have hd23 : Disjoint F₂ F₃ :=
    (Disjoint.mono_right Finset.subset_union_right hd3_12).symm
  have hd14 : Disjoint F₁ F₄ :=
    (Disjoint.mono_right (Finset.subset_union_left.trans Finset.subset_union_left) hd4_123).symm
  have hd24 : Disjoint F₂ F₄ :=
    (Disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left) hd4_123).symm
  have hd34 : Disjoint F₃ F₄ :=
    (Disjoint.mono_right Finset.subset_union_right hd4_123).symm
  let Qsum : ℕ := (∏ p ∈ F₁, p ^ 2) + (∏ p ∈ F₂, p ^ 2) +
      (∏ p ∈ F₃, p ^ 2) + (∏ p ∈ F₄, p ^ 2)
  let X₀ : ℕ := max 23887872001 (5000 * (Qsum + 10))
  apply le_lowerDensity_of_eventually
  rw [Filter.eventually_atTop]
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : 23887872000 < X := by
    have : 23887872001 ≤ X := (le_max_left _ _).trans hX
    omega
  have hX2 : 5000 * (Qsum + 10) ≤ X := (le_max_right _ _).trans hX
  have hX480 : 480 ≤ X := by omega
  let T := (Finset.range X).filter (fun m => m % 240 = 216)
  let B := T.filter (fun m => ¬ m.IsUntouchable)
  let U := (Finset.range X).filter (fun m => m.IsUntouchable)
  have hT_ge : X / 240 - 2 ≤ T.card := target_prog_card_ge X hX480
  have hT_split : (T.filter (fun m => m.IsUntouchable)).card + B.card = T.card :=
    Finset.card_filter_add_card_filter_not (s := T) (fun m => m.IsUntouchable)
  have hTU_sub : T.filter (fun m => m.IsUntouchable) ⊆ U := by
    intro m hm
    simp only [T, U, Finset.mem_filter] at hm ⊢
    exact ⟨hm.1.1, hm.2⟩
  have hU_add_B : T.card ≤ U.card + B.card := by
    have := Finset.card_le_card hTU_sub
    omega
  let pre (m : ℕ) : ℕ := if h : ∃ n : ℕ, s n = m then Classical.choose h else 0
  have hpre_spec : ∀ m ∈ B, s (pre m) = m := by
    intro m hm
    simp only [B, Finset.mem_filter, isUntouchable_iff, Classical.not_not] at hm
    dsimp only [pre]
    rw [dite_eq_left_of_eq_true (eq_true hm.2)]
    exact Classical.choose_spec hm.2
  have hpre_inj : Set.InjOn pre B := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hs1 := hpre_spec m₁ hm₁
    have hs2 := hpre_spec m₂ hm₂
    rw [← hs1, ← hs2, heq]
  let Cover := (Finset.range (X / 2880 + 1)).image (fun k => k * k) ∪
      (Finset.range (X / 360 + 1)).image (fun q => 240 * q + 24) ∪
      ((Finset.range (2 * X)).filter (noHit F₁)) ∪
      ((Finset.range (2 * X)).filter (noHit F₂)) ∪
      ((Finset.range (2 * X)).filter (noHit F₃)) ∪
      ((Finset.range (2 * X)).filter (noHit F₄))
  have hB_sub : B.image pre ⊆ Cover := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨m, hmB, rfl⟩ := hn
    have hsm : s (pre m) = m := hpre_spec m hmB
    simp only [B, T, Finset.mem_filter, Finset.mem_range] at hmB
    exact preimage_classification hodd₁ hodd₂ hodd₃ hodd₄
      hd12 hd13 hd14 hd23 hd24 hd34 hX1
      (by rw [hsm]; exact hmB.1.1) (by rw [hsm]; exact hmB.1.2)
  have hB_le_Cover : B.card ≤ Cover.card := by
    rw [← Finset.card_image_of_injOn hpre_inj]
    exact Finset.card_le_card hB_sub
  have hCover_le : Cover.card ≤
      (X / 2880 + 1) + (X / 360 + 1) +
      ((Finset.range (2 * X)).filter (noHit F₁)).card +
      ((Finset.range (2 * X)).filter (noHit F₂)).card +
      ((Finset.range (2 * X)).filter (noHit F₃)).card +
      ((Finset.range (2 * X)).filter (noHit F₄)).card := by
    dsimp only [Cover]
    have u1 := Finset.card_union_le
      ((Finset.range (X / 2880 + 1)).image (fun k => k * k) ∪
        (Finset.range (X / 360 + 1)).image (fun q => 240 * q + 24) ∪
        ((Finset.range (2 * X)).filter (noHit F₁)) ∪
        ((Finset.range (2 * X)).filter (noHit F₂)) ∪
        ((Finset.range (2 * X)).filter (noHit F₃)))
      ((Finset.range (2 * X)).filter (noHit F₄))
    have u2 := Finset.card_union_le
      ((Finset.range (X / 2880 + 1)).image (fun k => k * k) ∪
        (Finset.range (X / 360 + 1)).image (fun q => 240 * q + 24) ∪
        ((Finset.range (2 * X)).filter (noHit F₁)) ∪
        ((Finset.range (2 * X)).filter (noHit F₂)))
      ((Finset.range (2 * X)).filter (noHit F₃))
    have u3 := Finset.card_union_le
      ((Finset.range (X / 2880 + 1)).image (fun k => k * k) ∪
        (Finset.range (X / 360 + 1)).image (fun q => 240 * q + 24) ∪
        ((Finset.range (2 * X)).filter (noHit F₁)))
      ((Finset.range (2 * X)).filter (noHit F₂))
    have u4 := Finset.card_union_le
      ((Finset.range (X / 2880 + 1)).image (fun k => k * k) ∪
        (Finset.range (X / 360 + 1)).image (fun q => 240 * q + 24))
      ((Finset.range (2 * X)).filter (noHit F₁))
    have u5 := Finset.card_union_le
      ((Finset.range (X / 2880 + 1)).image (fun k => k * k))
      ((Finset.range (X / 360 + 1)).image (fun q => 240 * q + 24))
    have c1 : ((Finset.range (X / 2880 + 1)).image (fun k => k * k)).card ≤ X / 2880 + 1 :=
      Finset.card_image_le.trans_eq (Finset.card_range _)
    have c2 : ((Finset.range (X / 360 + 1)).image (fun q => 240 * q + 24)).card ≤ X / 360 + 1 :=
      Finset.card_image_le.trans_eq (Finset.card_range _)
    omega
  have hb1 := card_noHit_two_mul_le hodd₁ hprod₁ X
  have hb2 := card_noHit_two_mul_le hodd₂ hprod₂ X
  have hb3 := card_noHit_two_mul_le hodd₃ hprod₃ X
  have hb4 := card_noHit_two_mul_le hodd₄ hprod₄ X
  have hdiv2880 : ((X / 2880 : ℕ) : ℝ) ≤ (X : ℝ) / 2880 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self X 2880
  have hdiv360 : ((X / 360 : ℕ) : ℝ) ≤ (X : ℝ) / 360 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self X 360
  have hT_r : (X : ℝ) / 240 - 3 ≤ (T.card : ℝ) := by
    have hT_ge' : X / 240 ≤ T.card + 2 := by omega
    have hdiv240 := Nat.div_add_mod X 240
    have hrem240 : X % 240 < 240 := Nat.mod_lt X (by norm_num)
    have hnat : X ≤ 240 * T.card + 720 := by linarith
    have hr : (X : ℝ) ≤ 240 * (T.card : ℝ) + 720 := by exact_mod_cast hnat
    linarith
  have hB_r : (B.card : ℝ) ≤ (X : ℝ) / 2880 + (X : ℝ) / 360 + (X : ℝ) / 3000 + (Qsum : ℝ) + 2 := by
    have hnat_r : (B.card : ℝ) ≤
        ((X / 2880 : ℕ) : ℝ) + 1 + (((X / 360 : ℕ) : ℝ) + 1) +
        (((Finset.range (2 * X)).filter (noHit F₁)).card : ℝ) +
        (((Finset.range (2 * X)).filter (noHit F₂)).card : ℝ) +
        (((Finset.range (2 * X)).filter (noHit F₃)).card : ℝ) +
        (((Finset.range (2 * X)).filter (noHit F₄)).card : ℝ) := by
      exact_mod_cast hB_le_Cover.trans hCover_le
    have hQsum_r : (Qsum : ℝ) = ((∏ p ∈ F₁, p ^ 2 : ℕ) : ℝ) + ((∏ p ∈ F₂, p ^ 2 : ℕ) : ℝ) +
        ((∏ p ∈ F₃, p ^ 2 : ℕ) : ℝ) + ((∏ p ∈ F₄, p ^ 2 : ℕ) : ℝ) := by
      dsimp only [Qsum]; simp only [Nat.cast_add]
    linarith
  have hUB_r : (T.card : ℝ) ≤ (U.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hU_add_B
  have hX2_r : 5000 * ((Qsum : ℝ) + 10) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hU_ge : (X : ℝ) / 2000 ≤ (U.card : ℝ) := by
    linarith
  rw [partialDensity_univ_eq]
  have hU_eq : ((Finset.range X).filter (· ∈ {n : ℕ | n.IsUntouchable})) = U := rfl
  rw [hU_eq]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := by omega
    exact Nat.cast_pos.mpr this
  rw [le_div_iff₀ hX_pos]
  linarith

end SigmaProof

/-- Erdos [Er73b] showed that a positive lower density set of natural numbers are untouchable
(cannot be written as `σ(n) - n`). Verbatim theorem signature from
`FormalConjectures/ErdosProblems/418.lean`. -/
public theorem erdos_418.variants.sigma :
    0 < {n : ℕ | n.IsUntouchable}.lowerDensity :=
  lt_of_lt_of_le (by norm_num) SigmaProof.one_div_two_thousand_le_lowerDensity

end Erdos418

