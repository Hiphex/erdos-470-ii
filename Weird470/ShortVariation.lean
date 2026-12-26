module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Weird470.ShortIntervals

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def diffSum (q u v : ℕ) (f : ℕ → V) :=
  (∑ n ∈ progSeg u v q, f n) - (q:ℝ)⁻¹ • ∑ n ∈ Ioc u v, f n

def countDiff (q u v : ℕ) :=
  ((progSeg u v q).card:ℝ) - ((Ioc u v).card:ℝ)/q

lemma diff_step (q : ℕ) (hu : u ≤ v) (f : ℕ → V) :
    diffSum q u (v+1) f - countDiff q u (v+1) • f (v+1) =
      diffSum q u v f - countDiff q u v • f (v+1) := by
  let D := fun n => f n - f (v+1)
  have he (w : ℕ) : diffSum q u w f - countDiff q u w • f (v+1) = diffSum q u w D := by
    unfold diffSum countDiff D
    simp only [sum_sub_distrib,sum_const,sub_smul,smul_sub]
    rw [div_eq_inv_mul,mul_smul]
    simp only [Nat.cast_smul_eq_nsmul]
    abel
  rw [he,he]
  unfold diffSum progSeg
  have hz : D (v+1) = 0 := sub_self _
  simp only [sum_filter,sum_Ioc_succ_top hu,hz,ite_self,add_zero]

lemma diff_variation (hq : 1 ≤ q) (hu : u ≤ v) (f : ℕ → V) :
    ‖diffSum q u v f - countDiff q u v • f (v+1)‖ ≤
      ∑ n ∈ Ioc u v, ‖f (n+1)-f n‖ := by
  induction v,hu using Nat.le_induction with
  | base => simp [diffSum,countDiff,progSeg]
  | succ v hu ih =>
    rw [sum_Ioc_succ_top hu]
    have he := diff_step q hu f
    have he' : diffSum q u (v+1) f - countDiff q u (v+1) • f (v+1+1) =
        diffSum q u v f - countDiff q u v • f (v+1) +
        countDiff q u (v+1) • (f (v+1) - f (v+1+1)) := by
      rw [← he,smul_sub]
      abel
    rw [he']
    apply (norm_add_le _ _).trans
    apply add_le_add ih
    rw [norm_smul,Real.norm_eq_abs,norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) (prog_diff (by omega) hq)

lemma diff_bound (hq : 1 ≤ q) (hu : u ≤ v) (f : ℕ → V) :
    ‖diffSum q u v f‖ ≤ (∑ n ∈ Ioc u v, ‖f (n+1)-f n‖) + ‖f (v+1)‖ := by
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add (diff_variation hq hu f) ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (prog_diff hu hq)

lemma diff_mono (hq : 1 ≤ q) (hu : u ≤ v) {f : ℕ → ℝ}
    (h₀ : ∀ n, 0 ≤ f n) (hd : ∀ n ∈ Ioc u v, f (n+1) ≤ f n) :
    |diffSum q u v f| ≤ f (u+1) := by
  rw [← Real.norm_eq_abs]
  apply (diff_bound hq hu f).trans
  have he : (∑ n ∈ Ioc u v, ‖f (n+1) - f n‖) = f (u+1)-f (v+1) := by
    induction v,hu using Nat.le_induction with
    | base => simp
    | succ v hu ih =>
      have hd' := hd (v+1) (mem_Ioc.mpr ⟨by omega,le_rfl⟩)
      rw [sum_Ioc_succ_top hu,ih (fun n hn => hd n ((Ioc_subset_Ioc_right
        (Nat.le_succ v)) hn)),Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hd')]
      ring
  rw [he,Real.norm_eq_abs,abs_of_nonneg (h₀ _),sub_add_cancel]

lemma phase_gap (x y : ℝ) :
    ‖phase x - phase y‖ ≤ 8*|x-y| := by
  have he : phase x - phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,← phase_add,sub_add_cancel,one_mul]
  rw [he,norm_mul,norm_phase,mul_one]
  exact (norm_phase_sub_one_le _).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _))

lemma short_step (X : ℕ) (β : ℝ) (n : ℕ) :
    ‖shortPhase X 0 β (n+1) - shortPhase X 0 β n‖ ≤ 8*|β| := by
  unfold shortPhase
  apply (phase_gap _ _).trans_eq
  simp only [Nat.cast_add,Nat.cast_one,zero_mul,zero_div,zero_add]
  congr 2
  ring

lemma diff_short (h : LocalRange X H u v e) (hq : 1 ≤ q) (β : ℝ) :
    ‖diffSum q u v (shortPhase X 0 β)‖ ≤ 64*|β| * H+1 := by
  refine (diff_bound hq h.order _).trans (add_le_add ?_ (by simp [shortPhase]))
  apply (sum_le_sum (s:=Ioc u v) (fun n _ => short_step X β n)).trans
  rw [sum_const,nsmul_eq_mul,h.card]
  exact (mul_le_mul_of_nonneg_right h.length (by positivity : 0 ≤ 8*|β|)).trans_eq (by ring)

lemma diff_harmonic (hq : 1 ≤ q) (hu : u ≤ v) :
    |diffSum q u v (fun n => 1/(n:ℝ))| ≤ 1/((u+1:ℕ):ℝ) := by
  apply diff_mono hq hu (fun _ => by positivity)
  intro n hn
  have hn' : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ n)


end Transfer
end Erdos470.Elementary
end
