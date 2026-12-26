import TypeI

open Finset PrimeReduction PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Smoothing

/-! # Finite smoothing and Fourier decay for Type I -/
variable {X H A B y : ℕ} {w : ℕ → ℝ} {T E : ℝ}

theorem row_wave (hs : Scale X H A) (hy : y ∈ centers X H) (t : ℝ) :
    wave (outer X H) (entry A w y) t =
      phase (t*y) * wave (range (A+1)) w (-t) := by
  have hx := hs.large
  have ha := hs.width
  simp only [centers, mem_Icc] at hy
  simp only [wave, entry, Complex.ofReal_sum, sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hn : y-i ∈ outer X H := mem_Icc.mpr (by omega)
  rw [sum_eq_single_of_mem (y-i) hn]
  · rw [if_pos (show y-i+i=y by omega), Nat.cast_sub (show i ≤ y by omega),
      show t*((y:ℝ)-i) = t*y+(-t)*i by ring, phase_add]
    ring
  · intro n _ hne
    rw [if_neg (show n+i ≠ y by omega), Complex.ofReal_zero, zero_mul]

theorem test_wave (hs : Scale X H A) (t : ℝ) :
    wave (outer X H) (test X H A w) t =
    wave (centers X H) (fluct X H A w) t * wave (range (A+1)) w (-t) := by
  simp only [wave, test, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  simp_rw [Complex.ofReal_mul, mul_assoc]
  rw [← mul_sum]
  have he := row_wave (w := w) hs hy t
  unfold wave at he
  rw [he]

theorem Kernel.norm_wave (hw : Kernel A w) (t : ℝ) :
    ‖wave (range (A+1)) w t‖ ≤ 1 := by
  unfold wave
  refine (norm_sum_le _ _).trans ?_
  rw [← hw.total]
  apply sum_le_sum
  intro i hi
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hw.nonneg i hi)]

def box (B : ℕ) (t : ℝ) := ∑ j ∈ range B, phase (t*j)

theorem box_bound (B : ℕ) {t : ℝ} (ht : |t| ≤ 1/2) :
    ‖box B t‖ * |t| ≤ 1 := by
  have he : box B t * (phase t - 1) = phase (B*t) - 1 := by
    unfold box
    simp_rw [mul_comm t (_:ℝ), phase_nat_mul]
    exact geom_sum_mul _ _
  have he' : ‖box B t‖ * ‖phase t - 1‖ ≤ 2 := by
    rw [← norm_mul, he]
    have bound := norm_sub_le (phase (B*t)) 1
    norm_num [norm_phase] at bound
    exact bound
  nlinarith only [he', mul_le_mul_of_nonneg_left (le_norm_phase_sub_one ht)
    (norm_nonneg (box B t))]

theorem triangle_wave (ha : 2*B ≤ A+2) (t : ℝ) :
    wave (range (A+1)) (triangle B) t =
      box B t ^ 2 / ((B:ℂ)*B) := by
  have hid : (∑ i ∈ range (A+1),
      (∑ j ∈ range B, ∑ k ∈ range B, (if i=j+k then (1:ℂ) else 0)) * phase (t*i)) =
      box B t ^ 2 := by
    unfold box
    simp only [sum_mul]
    rw [sum_comm, sq, sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hj hk
    have hi : j+k ∈ range (A+1) := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem (j+k) hi]
    · simp only [ite_true, one_mul, Nat.cast_add,mul_add,phase_add]
    · intro i _ hne
      simp [hne]
  unfold wave triangle
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    apply_ite Complex.ofReal, Complex.ofReal_one,Complex.ofReal_zero, div_mul_eq_mul_div]
  rw [← sum_div,hid]

theorem triangle_decay (ha : 2*B ≤ A+2) (_hb : 0 < B) {t : ℝ}
    (ht : |t| ≤ 1/2) :
    ‖wave (range (A+1)) (triangle B) t‖ * t^2 ≤ 1/((B:ℝ)^2) := by
  have h := box_bound B ht
  have h' := pow_le_pow_left₀ (mul_nonneg (norm_nonneg (box B t)) (abs_nonneg t)) h 2
  rw [mul_pow,sq_abs,one_pow] at h'
  rw [triangle_wave ha, norm_div,norm_pow,norm_mul,Complex.norm_natCast,
    div_mul_eq_mul_div, ← sq]
  exact div_le_div_of_nonneg_right h' (sq_nonneg _)

theorem wave_total (hw : Kernel A w) (hs : Scale X H A) (t : ℝ) :
    ‖wave (centers X H) (fluct X H A w) t‖ ≤ (4*(H:ℝ)+1)*192 := by
  unfold wave
  apply (norm_sum_le _ _).trans
  have hx := hs.large
  have hc : (centers X H).card = 4*H+1 := by rw [centers, Nat.card_Icc]; omega
  calc
    _ ≤ ∑ _y ∈ centers X H, (192:ℝ) := by
      apply sum_le_sum
      intro y hy
      rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact fluct_bound hw hs hy
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc]; push_cast; rfl

def decayCost (H B : ℕ) := (4*(H:ℝ)+1)*192 / ((B:ℝ)^2)

theorem test_decay (hs : Scale X H A) (hb : 0 < B) (ha : 2*B ≤ A+2)
    (ha' : A+1 ≤ 3*B) {t : ℝ} (ht : |t| ≤ 1/2) :
    ‖wave (outer X H) (test X H A (triangle B)) t‖ * t^2 ≤ decayCost H B := by
  have hh := triangle_decay ha hb (t := -t) (by simpa using ht)
  rw [neg_sq] at hh
  have hm := wave_total (triangle_kernel hb ha ha') hs t
  rw [test_wave hs,norm_mul,mul_assoc]
  unfold decayCost
  rw [div_eq_mul_one_div]
  exact mul_le_mul hm hh (by positivity) (by positivity)

def primeError (X n : ℕ) : ℝ :=
  (if n.Prime then Real.log (X:ℝ) else 0) - 1

def shifted (X H i : ℕ) := (outer X H).filter (fun n => n+i ∈ centers X H)

theorem shifted_eq (hs : Scale X H A) {i : ℕ} (hi : i ∈ range (A+1)) :
    shifted X H i = Icc (X-2*H-i) (X+2*H-i) := by
  have hx := hs.large
  have ha := hs.width
  rw [mem_range] at hi
  ext n
  simp only [shifted, outer, centers, mem_filter, mem_Icc]
  omega

def pairing (s : Finset ℕ) (f : ℕ → ℝ) (a : ℕ → ℂ) :=
  ∑ n ∈ s, (f n:ℂ) * a n

theorem fluct_as_sum (hw : Kernel A w) (hs : Scale X H A) (hy : y ∈ centers X H) :
    fluct X H A w y = ∑ n ∈ outer X H, primeError X n * entry A w y n := by
  unfold fluct primeError
  simp_rw [sub_mul, one_mul]
  rw [sum_sub_distrib, row_eq hw hy hs.width hs.large, sum_filter, mul_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  split <;> simp

theorem fluct_pair (hw : Kernel A w) (hs : Scale X H A) (a : ℕ → ℂ) :
    pairing (centers X H) (fluct X H A w) a =
    ∑ i ∈ range (A+1), (w i:ℂ) * pairing (shifted X H i) (primeError X) (fun n => a (n+i)) := by
  unfold pairing shifted
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm (s := range (A+1))]
  have hrepr : (∑ y ∈ centers X H, (fluct X H A w y:ℂ)*a y) =
      ∑ y ∈ centers X H, ∑ n ∈ outer X H, ∑ i ∈ range (A+1),
        (primeError X n:ℂ) * (if n+i=y then (w i:ℂ) else 0) * a y := by
    apply sum_congr rfl
    intro y hy
    rw [fluct_as_sum hw hs hy]
    simp only [entry,Complex.ofReal_sum, Complex.ofReal_mul,apply_ite Complex.ofReal,
      Complex.ofReal_zero, sum_mul, mul_sum]
  rw [hrepr,sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hm : n+i ∈ centers X H
  · rw [sum_eq_single_of_mem (n+i) hm]
    · rw [if_pos rfl, if_pos hm]
      ring
    · intro z _ hz
      rw [if_neg (Ne.symm hz),mul_zero,zero_mul]
  · rw [if_neg hm,mul_zero]
    apply sum_eq_zero
    intro y hy
    have he : n+i ≠ y := by rintro rfl; contradiction
    rw [if_neg he,mul_zero,zero_mul]

theorem test_pair (hs : Scale X H A) (a : ℕ → ℂ) :
    pairing (outer X H) (test X H A w) a =
    ∑ j ∈ range (A+1), (w j:ℂ) * pairing (centers X H) (fluct X H A w) (fun y => a (y-j)) := by
  unfold pairing test
  have ha := hs.width
  have hx := hs.large
  simp only [entry,Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_zero, sum_mul, mul_sum]
  rw [sum_comm,sum_comm (s := range (A+1))]
  apply sum_congr rfl
  intro y hy
  simp only [centers,mem_Icc] at hy
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hn : y-j ∈ outer X H := mem_Icc.mpr (by omega)
  rw [sum_eq_single_of_mem (y-j) hn]
  · rw [if_pos (show y-j+j=y by omega)]
    ring
  · intro n _ hne
    rw [if_neg (show n+j ≠ y by omega),mul_zero,zero_mul]

theorem Kernel.average (hw : Kernel A w) {Z : ℕ → ℂ}
    (hz : ∀ j ∈ range (A+1), ‖Z j‖ ≤ E) :
    ‖∑ j ∈ range (A+1), (w j:ℂ) * Z j‖ ≤ E := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (A+1), w j * E := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (hw.nonneg j hj)]
      exact mul_le_mul_of_nonneg_left (hz j hj) (hw.nonneg j hj)
    _ = _ := by rw [← sum_mul, hw.total, one_mul]

theorem test_pair_bound (hw : Kernel A w) (hs : Scale X H A) {a : ℕ → ℂ}
    (hz : ∀ i ∈ range (A+1), ∀ j ∈ range (A+1),
        ‖pairing (shifted X H i) (primeError X) (fun n => a (n+i-j))‖ ≤ E) :
    ‖pairing (outer X H) (test X H A w) a‖ ≤ E := by
  rw [test_pair hs]
  apply hw.average
  intro j hj
  rw [fluct_pair hw hs]
  apply hw.average
  intro i hi
  exact hz i hi j hj

def quadratic (c : ℕ) (α β : ℝ) (n : ℕ) :=
  phase (α*((n:ℝ)-c)^2 + β*((n:ℝ)-c))

/-- The only estimate on primes in this step. The center is fixed,
and all the summation intervals have length 4H+1. -/
def PrimeWaves (X H A c : ℕ) (P Q E : ℝ) : Prop :=
  ∀ i ∈ range (A+1), ∀ α β : ℝ, |α| ≤ P → |β| ≤ Q →
    ‖pairing (shifted X H i) (primeError X) (quadratic c α β)‖ ≤ E

variable {P Q α β : ℝ} {c : ℕ}

theorem PrimeWaves.quadratic_test (hp : PrimeWaves X H A c P Q E)
    (hw : Kernel A w) (hs : Scale X H A) (ha : |α| ≤ P)
    (hb : |β| + 2*P*A ≤ Q) :
    ‖pairing (outer X H) (test X H A w) (quadratic c α β)‖ ≤ E := by
  apply test_pair_bound hw hs
  intro i hi j hj
  let z : ℝ := (i:ℝ)-j
  have hz : |z| ≤ A := by
    have hi' : (i:ℝ) ≤ A := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hj' : (j:ℝ) ≤ A := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    have hi0 : 0 ≤ (i:ℝ) := by positivity
    have hj0 : 0 ≤ (j:ℝ) := by positivity
    unfold z
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hb' : |β+2*α*z| ≤ Q := by
    refine (abs_add_le _ _).trans (le_trans ?_ hb)
    simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul ha hz (abs_nonneg z) ((abs_nonneg α).trans ha)]
  have hh := hp i hi α (β+2*α*z) ha hb'
  have hc : pairing (shifted X H i) (primeError X) (fun n => quadratic c α β (n+i-j)) =
      phase (α*z^2+β*z) * pairing (shifted X H i) (primeError X)
        (quadratic c α (β+2*α*z)) := by
    unfold pairing
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hl := hs.large
    have hw' := hs.width
    rw [mem_range] at hj
    simp only [shifted,mem_filter,centers,mem_Icc] at hn
    have hu : j ≤ n+i := by omega
    have hph : quadratic c α β (n+i-j) =
        phase (α*z^2+β*z) * quadratic c α (β+2*α*z) n := by
      unfold quadratic
      rw [← phase_add,Nat.cast_sub hu, Nat.cast_add]
      congr 1
      unfold z
      ring
    dsimp only
    rw [hph]
    ring
  rw [hc,norm_mul,norm_phase,one_mul]
  exact hh

theorem PrimeWaves.linear_test (hp : PrimeWaves X H A c P Q E)
    (hw : Kernel A w) (hs : Scale X H A) (hP : 0 ≤ P)
    {t : ℝ} (ht : |t| ≤ Q) :
    ‖wave (outer X H) (test X H A w) t‖ ≤ E := by
  have h' : PrimeWaves X H A c 0 Q E := by
    intro i hi α β ha hb
    exact hp i hi α β (ha.trans hP) hb
  have hh := h'.quadratic_test (α := 0) (β := t) hw hs (by simp) (by simpa using ht)
  have h : wave (outer X H) (test X H A w) t =
      phase (t*c) * pairing (outer X H) (test X H A w) (quadratic c 0 t) := by
    unfold wave pairing
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    rw [mul_left_comm, quadratic, ← phase_add]
    congr 2
    ring
  rw [h, norm_mul, norm_phase, one_mul]
  exact hh

def typeICost (H B U : ℕ) (T E : ℝ) :=
  E*(1+Real.log (U:ℝ)) + U*(2 * major E (decayCost H B) T/T)

theorem PrimeWaves.typeI {U : ℕ} (hp : PrimeWaves X H A c P Q E)
    (hs : Scale X H A) (hb : 0 < B) (ha : 2*B ≤ A+2) (ha' : A+1 ≤ 3*B)
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 < T) (hQ : T ≤ Q) :
    PrimeReduction.typeI X (3*H) U (test X H A (triangle B)) ≤ typeICost H B U T E := by
  have hw := triangle_kernel hb ha ha'
  have h : LinearInput (outer X H) (test X H A (triangle B)) E (decayCost H B) T := by
    refine ⟨hT,hE,by unfold decayCost; positivity,?_,?_⟩
    · intro t ht h'
      exact hp.linear_test hw hs hP (by rw [abs_of_nonneg ht]; exact h'.trans hQ)
    · intro t ht h'
      exact test_decay hs hb ha ha' (by rw [abs_of_pos (hT.trans ht)]; exact h')
  exact h.typeI_bound

#print axioms triangle_decay
#print axioms test_pair_bound
#print axioms PrimeWaves.quadratic_test
#print axioms PrimeWaves.typeI

end Erdos470.Smoothing
end
