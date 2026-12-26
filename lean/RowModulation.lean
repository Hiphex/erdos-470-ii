import DftEnergy

/-!
# Row-dependent phase corrections

A finite matrix estimate uniform in bounded column coefficients tolerates
a small, different frequency perturbation in each row. Each binary digit
of the column label contributes one separable correction.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Cyclic

variable {α β : Type} [Fintype α] [Fintype β]

/-- An upper bound on the output energy for every bounded column vector. -/
def MatrixBound (W : α → β → ℂ) (E : ℝ) : Prop :=
  ∀ b : β → ℂ, (∀ t, ‖b t‖ ≤ 1) →
    (∑ u : α, ‖∑ t : β, W u t * b t‖^2) ≤ E

variable {W : α → β → ℂ} {E c : ℝ}

theorem MatrixBound.nonneg (h : MatrixBound W E) : 0 ≤ E := by
  simpa using h (fun _ => 0) (by simp)

private lemma norm_add_mul_sq (x y z : ℂ) (hc : 0 ≤ c) (hz : ‖z‖ ≤ c) :
    ‖x + z*y‖^2 ≤ (1+c) * (‖x‖^2 + c * ‖y‖^2) := by
  have h : ‖x + z*y‖ ≤ ‖x‖ + c * ‖y‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) _
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith [mul_nonneg hc (sq_nonneg (‖x‖ - ‖y‖))]

/-- A separable perturbation uses the same initial estimate twice. -/
theorem MatrixBound.mask (h : MatrixBound W E) (hc : 0 ≤ c)
    {z : α → ℂ} {v : β → ℂ} (hz : ∀ u, ‖z u‖ ≤ c) (hv : ∀ t, ‖v t‖ ≤ 1) :
    MatrixBound (fun u t => W u t * (1 + z u * v t)) ((1+c)^2 * E) := by
  intro b hb
  let x (u : α) := ∑ t : β, W u t * b t
  let y (u : α) := ∑ t : β, W u t * (v t * b t)
  have hx : ∑ u : α, ‖x u‖^2 ≤ E := h b hb
  have hy : ∑ u : α, ‖y u‖^2 ≤ E := by
    apply h (fun t => v t * b t)
    intro t
    rw [norm_mul]
    exact mul_le_one₀ (hv _) (norm_nonneg _) (hb _)
  have he (u : α) : (∑ t : β, W u t * (1 + z u * v t) * b t) = x u + z u * y u := by
    unfold x y
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ring
  simp only [he]
  calc
    _ ≤ ∑ u : α, (1+c) * (‖x u‖^2 + c * ‖y u‖^2) :=
      sum_le_sum fun u _ => norm_add_mul_sq _ _ _ hc (hz u)
    _ ≤ (1+c) * (E + c * E) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hx (mul_le_mul_of_nonneg_left hy hc)) (by positivity)
    _ = _ := by ring

private lemma peel_bit (t : ℕ) (x : ℝ) :
    phase (x * t) = phase ((2*x) * (↑(t/2) : ℝ)) *
      (1 + (phase x - 1) * (if t % 2 = 0 then 0 else 1)) := by
  by_cases h : t % 2 = 0
  · have ht : (t:ℝ) = 2 * (↑(t/2) : ℝ) := by exact_mod_cast (by omega : t = 2*(t/2))
    rw [if_pos h, mul_zero, add_zero, mul_one, ht]
    congr 1
    ring
  · have ht : (t:ℝ) = 2 * (↑(t/2) : ℝ) + 1 :=
      by exact_mod_cast (by omega : t = 2*(t/2)+1)
    rw [if_neg h, mul_one, add_sub_cancel, ← phase_add, ht]
    congr 1
    ring

/-- A bound indexed by the bit length of the largest column label. -/
theorem MatrixBound.phase_bits (h : MatrixBound W E) {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {d : β → ℕ} (hd : ∀ t, d t < 2^k) {δ : α → ℝ} (hδ : ∀ u, |δ u| ≤ r) :
    MatrixBound (fun u t => W u t * phase (δ u * d t))
      (Real.exp (4*Real.pi*r*((2:ℝ)^k-1)) * E) := by
  induction k generalizing r d δ with
  | zero =>
    have he (t : β) : d t = 0 := by simpa using hd t
    simpa only [he, Nat.cast_zero, mul_zero, phase_zero, mul_one, pow_zero,
      sub_self, Real.exp_zero, one_mul] using h
  | succ k ih =>
    have hd' : ∀ t, d t / 2 < 2^k := by
      intro t
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hd t
    have hδ' : ∀ u, |2 * δ u| ≤ 2*r := by
      intro u
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (hδ _) (by norm_num)
    let z (u : α) := phase (δ u) - 1
    let v (t : β) : ℂ := if d t % 2 = 0 then 0 else 1
    have hz (u : α) : ‖z u‖ ≤ 2 * Real.pi * r :=
      (norm_phase_sub_one_le _).trans (mul_le_mul_of_nonneg_left (hδ _) (by positivity))
    have hv (t : β) : ‖v t‖ ≤ 1 := by unfold v; split <;> simp
    have h₀ := ih (r := 2*r) (d := fun t => d t/2) (δ := fun u => 2*δ u)
      (by positivity) hd' hδ'
    have h₁ := h₀.mask (z := z) (v := v) (by positivity) hz hv
    intro b hb
    have hform (u : α) (t : β) : W u t * phase (δ u * d t) =
        W u t * phase ((2*δ u) * (↑(d t / 2) : ℝ)) * (1 + z u * v t) := by
      rw [peel_bit, ← mul_assoc]
    simp only [hform]
    apply (h₁ b hb).trans
    have he : 1 + 2 * Real.pi * r ≤ Real.exp (2 * Real.pi * r) :=
      by rw [add_comm]; exact Real.add_one_le_exp _
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h.nonneg
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
      (Real.exp_pos _).le).trans_eq
    rw [sq, ← Real.exp_add, ← Real.exp_add, pow_succ]
    congr 1
    ring



variable {N : ℕ} [NeZero N]

/-- Perturbing each row's Fourier frequency by at most half a grid step
increases the energy by at most exp(4π), uniformly in the group size. -/
theorem MatrixBound.rounded {W : α → ZMod N → ℂ} (h : MatrixBound W E)
    {δ : α → ℝ} (hδ : ∀ u, |δ u| ≤ 1/2) :
    MatrixBound (fun u t => W u t * phase (-δ u / N * t.val)) (Real.exp (4*Real.pi) * E) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hbits (t : ZMod N) : t.val < 2^(Nat.log 2 N).succ :=
    t.val_lt.trans (Nat.lt_pow_succ_log_self (by decide) N)
  have hδ' (u : α) : |-δ u / N| ≤ (1/2:ℝ)/N := by
    rw [abs_div, abs_neg, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (hδ u) hn.le
  have hm := h.phase_bits (k := (Nat.log 2 N).succ) (r := (1/2:ℝ)/N)
    (d := ZMod.val) (δ := fun u => -δ u / N) (by positivity) hbits hδ'
  intro b hb
  apply (hm b hb).trans
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  apply Real.exp_le_exp.mpr
  have hp : (2:ℝ)^(Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne N)
  rw [pow_succ, mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  linarith

/-- A correlation kernel, including the normalization of the mean. -/
def corrMatrix (p : ZMod N → ℂ) (u t : ZMod N) :=
  (N:ℂ)⁻¹ * (p t * conj (p (t+u)))

theorem corr_matrix_bound {p : ZMod N → ℂ} (hp : ∀ k, ‖hat p k‖ ≤ E) :
    MatrixBound (corrMatrix p) (E^2 * ∑ t : ZMod N, ‖p t‖^2) := by
  intro b hb
  have he (u : ZMod N) :
      (∑ t : ZMod N, corrMatrix p u t * b t) = corr (fun t => p t * b t) p u := by
    rw [corr, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold corrMatrix
    ring
  simp only [he]
  apply (corr_energy_le _ hp).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb _)

/-- The integer i is fixed across rows. The fractional parts δ can vary. -/
def roundedCorr (p : ZMod N → ℂ) (δ : ZMod N → ℝ) (i : ℤ) (u : ZMod N) :=
  (N:ℂ)⁻¹ * ∑ t : ZMod N,
    p t * conj (p (t+u)) * phase (-((i:ℝ) + δ u) * t.val / N)

theorem rounded_corr_energy {p : ZMod N → ℂ} (hp : ∀ k, ‖hat p k‖ ≤ E)
    {δ : ZMod N → ℝ} (hδ : ∀ u, |δ u| ≤ 1/2) (i : ℤ) :
    ∑ u : ZMod N, ‖roundedCorr p δ i u‖^2 ≤
      Real.exp (4*Real.pi) * (E^2 * ∑ t : ZMod N, ‖p t‖^2) := by
  let b (t : ZMod N) := phase (-(i:ℝ) * t.val / N)
  have hb (t : ZMod N) : ‖b t‖ ≤ 1 := (norm_phase _).le
  have hm := (corr_matrix_bound hp).rounded hδ b hb
  apply le_trans (le_of_eq ?_) hm
  refine sum_congr rfl fun u _ => ?_
  congr 2
  rw [roundedCorr, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  dsimp only [corrMatrix,b]
  rw [mul_assoc _ _ (phase (-(i:ℝ) * t.val / N)),
    ← phase_add, ← mul_assoc]
  congr 2
  ring



/-! ## Cyclic correlations along rounded lines -/

/-- Multiply by the quadratic phase with coefficient x/2. -/
def chirp (x : ℝ) (f : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  f t * phase (x * (t.val:ℝ)^2 / 2)

/-- The multiplicative derivative, with conjugation on the shifted factor. -/
def pair (f : ZMod N → ℂ) (u t : ZMod N) : ℂ := f t * conj (f (t+u))

@[simp] theorem norm_chirp (x : ℝ) (f : ZMod N → ℂ) (t : ZMod N) :
    ‖chirp x f t‖ = ‖f t‖ := by simp [chirp]

theorem char_neg_mul (t : ZMod N) (k : ℤ) :
    ZMod.stdAddChar (-(t*(k:ZMod N))) = phase (-(t.val:ℝ)*(k:ℝ)/N) := by
  have he := stdAddChar_int N (-(t.val:ℤ)*k)
  push_cast at he
  rwa [ZMod.natCast_zmod_val, neg_mul] at he

private lemma chirp_quotient (x : ℝ) (f : ZMod N → ℂ) (u t : ZMod N)
    (h : f t ≠ 0 → t.val + u.val < N) :
    chirp x f t * conj (chirp x f (t+u)) =
      pair f u t * phase (-x * u.val * t.val - x * (u.val:ℝ)^2 / 2) := by
  by_cases hzero : f t = 0
  · simp [chirp, pair, hzero]
  rw [chirp, chirp, map_mul, mul_mul_mul_comm, ← phase_sub, ZMod.val_add_of_lt (h hzero), pair]
  congr 2
  push_cast
  ring

/-- Exact phase identity on one row, assuming no wraparound on the support. -/
theorem rounded_chirp_eq (x : ℝ) (f : ZMod N → ℂ) (u : ZMod N)
    (h : ∀ t, f t ≠ 0 → t.val + u.val < N) (d i : ℤ)
    {δ : ZMod N → ℝ} (hδ : δ u = (d:ℝ) - x*N*u.val) :
    hat (pair f u) ((d+i:ℤ):ZMod N) =
      phase (x * (u.val:ℝ)^2 / 2) * roundedCorr (chirp x f) δ i u := by
  rw [hat_apply, roundedCorr, mul_left_comm (phase _)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [char_neg_mul, chirp_quotient x f u t (h t), hδ]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hphase : -(t.val:ℝ)*((d+i:ℤ):ℝ)/N =
      x * (u.val:ℝ)^2 / 2 +
      ((-x * u.val * t.val - x * (u.val:ℝ)^2 / 2) +
        (-((i:ℝ)+((d:ℝ)-x*N*u.val)) * t.val / N)) := by
    push_cast
    field_simp
    ring
  rw [hphase, phase_add, phase_add]
  ring

/-- Along one rounded frequency line, energy is controlled by the largest
Fourier coefficient after removing the corresponding quadratic phase. -/
theorem rounded_strip (x : ℝ) (f : ZMod N → ℂ) (S : Finset (ZMod N))
    (h : ∀ u ∈ S, ∀ t, f t ≠ 0 → t.val + u.val < N)
    (d : ZMod N → ℤ) (hd : ∀ u ∈ S, |(d u:ℝ) - x*N*u.val| ≤ 1/2)
    (i : ℤ) (hp : ∀ k, ‖hat (chirp x f) k‖ ≤ E) :
    (∑ u ∈ S, ‖hat (pair f u) ((d u+i:ℤ):ZMod N)‖^2) ≤
      Real.exp (4*Real.pi) * (E^2 * ∑ t : ZMod N, ‖f t‖^2) := by
  let δ (u : ZMod N) := if u ∈ S then (d u:ℝ) - x*N*u.val else 0
  have hδ (u : ZMod N) : |δ u| ≤ 1/2 := by
    unfold δ
    split
    · exact hd _ (by assumption)
    · norm_num
  have he := rounded_corr_energy hp hδ i
  simp only [norm_chirp] at he
  apply le_trans _ he
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun u hu => le_of_eq ?_
  rw [rounded_chirp_eq x f u (h u hu) (d u) i (δ := δ) (if_pos hu), norm_mul,
    norm_phase, one_mul]

#print axioms MatrixBound.phase_bits
#print axioms MatrixBound.rounded
#print axioms rounded_corr_energy
#print axioms rounded_chirp_eq
#print axioms rounded_strip

end PrimeReduction.Cyclic
end
