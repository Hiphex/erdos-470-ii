import Resonance
import RowModulation

/-!
# Energy on the exceptional frequency strips

The first bound works for any major-frequency cover by finitely many
rounded lines. The application constructs such a cover using the
small-denominator alternative for the rectangular exponential kernel.
-/

open Finset
noncomputable section
namespace PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {f : ZMod N → ℂ} {U K : Finset (ZMod N)}
    {F E D : ℝ}

/-- On these rows the support of f never meets a cyclic wrap. -/
def NoWrap (f : ZMod N → ℂ) (U : Finset (ZMod N)) : Prop :=
  ∀ u ∈ U, ∀ t, f t ≠ 0 → t.val + u.val < N

def mass (f : ZMod N → ℂ) (u k : ZMod N) := ‖hat (pair f u) k‖^2

theorem mass_nonneg (f : ZMod N → ℂ) (u k : ZMod N) : 0 ≤ mass f u k := sq_nonneg _

theorem mass_le (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (u : ZMod N) (K : Finset (ZMod N)) :
    (∑ k ∈ K, mass f u k) ≤ F^4 := by
  have he (t : ZMod N) : ‖pair f u t‖^2 ≤ F^4 := by
    rw [pair, norm_mul, Complex.norm_conj, show (4:ℕ) = 2*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by rw [sq]; exact mul_le_mul (hf _) (hf _) (norm_nonneg _) hF) _
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ K)
    (fun k _ _ => mass_nonneg f u k))
  unfold mass
  rw [parseval]
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun t _ => he t))
    (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq
  rw [card_univ, ZMod.card, nsmul_eq_mul, inv_mul_cancel_left₀]
  exact_mod_cast NeZero.ne N

/-- The rounded frequency on the line x, plus a fixed integer offset i. -/
def line (x : ℝ) (i : ℤ) (u : ZMod N) : ZMod N :=
  ((round (x*N*u.val) + i : ℤ) : ZMod N)

def stripEnergy (E : ℝ) (f : ZMod N → ℂ) :=
  Real.exp (4*Real.pi) * (E^2 * ∑ t : ZMod N, ‖f t‖^2)

variable {ι : Type} {R : Finset ι} {I : Finset ℤ} {x : ι → ℝ}

theorem cover_energy (hwrap : NoWrap f U)
    (hp : ∀ r ∈ R, ∀ k, ‖hat (chirp (x r) f) k‖ ≤ E)
    (S : ZMod N → Finset (ZMod N))
    (hs : ∀ u ∈ U, ∀ k ∈ S u, ∃ r ∈ R, ∃ i ∈ I, k = line (x r) i u) :
    (∑ u ∈ U, ∑ k ∈ S u, mass f u k) ≤
    (R.card:ℝ) * I.card * stripEnergy E f := by
  let P := R ×ˢ I
  let k₀ (u : ZMod N) (p : ι × ℤ) := line (x p.1) p.2 u
  have hc (u : ZMod N) (hu : u ∈ U) : S u ⊆ P.image (k₀ u) := by
    intro k hk
    obtain ⟨r,hr,i,hi,he⟩ := hs u hu k hk
    exact mem_image.mpr ⟨(r,i),mem_product.mpr ⟨hr,hi⟩,he.symm⟩
  have he (p : ι × ℤ) (hp' : p ∈ P) :
      (∑ u ∈ U, mass f u (k₀ u p)) ≤ stripEnergy E f := by
    apply rounded_strip (x p.1) f U hwrap (fun u => round (x p.1 * N * u.val))
      _ p.2 (hp p.1 (mem_product.mp hp').1)
    intro u _
    rw [abs_sub_comm]
    exact abs_sub_round _
  calc
    _ ≤ ∑ u ∈ U, ∑ p ∈ P, mass f u (k₀ u p) := by
      refine sum_le_sum fun u hu => ?_
      exact (sum_le_sum_of_subset_of_nonneg (hc u hu) (fun k _ _ => mass_nonneg _ _ _)).trans
        (sum_image_le_of_nonneg (fun _ _ => mass_nonneg _ _ _))
    _ ≤ _ := by
      rw [sum_comm]
      apply (sum_le_card_nsmul _ _ _ he).trans_eq
      rw [nsmul_eq_mul, show P = _ from rfl, card_product, Nat.cast_mul]

/-- Sum a weighted Fourier energy using a small background and a cover of
the exceptional frequencies. Covers may overlap freely. -/
theorem spectral_cover (hwrap : NoWrap f U) (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F)
    (hp : ∀ r ∈ R, ∀ k, ‖hat (chirp (x r) f) k‖ ≤ E)
    (w : ZMod N → ZMod N → ℂ) (b : ZMod N → ℝ) (hb : ∀ u ∈ U, 0 ≤ b u)
    (hD : 0 ≤ D) (hw : ∀ u ∈ U, ∀ k ∈ K, ‖w u k‖ ≤ D)
    (hlarge : ∀ u ∈ U, ∀ k ∈ K, b u < ‖w u k‖ → ∃ r ∈ R, ∃ i ∈ I, k = line (x r) i u) :
    ‖∑ u ∈ U, ∑ k ∈ K, (mass f u k:ℂ) * w u k‖ ≤
      (∑ u ∈ U, b u) * F^4 + D * ((R.card:ℝ) * I.card * stripEnergy E f) := by
  let S (u : ZMod N) := K.filter (fun k => b u < ‖w u k‖)
  have hc : ∀ u ∈ U, ∀ k ∈ S u, ∃ r ∈ R, ∃ i ∈ I, k = line (x r) i u := by
    intro u hu k hk
    exact hlarge u hu k (mem_filter.mp hk).1 (mem_filter.mp hk).2
  have hcov := cover_energy hwrap hp S hc
  apply (norm_sum_le _ _).trans
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcov hD))
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  apply (norm_sum_le _ _).trans
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (mass_le hF hf u K) (hb u hu)) le_rfl)
  unfold S
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul, Complex.norm_of_nonneg (mass_nonneg f u k), mul_comm (mass f u k)]
  split
  · exact le_add_of_nonneg_of_le (mul_nonneg (hb u hu) (mass_nonneg _ _ _))
      (mul_le_mul_of_nonneg_right (hw _ hu _ hk) (mass_nonneg _ _ _))
  · rw [mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt (by assumption)) (mass_nonneg _ _ _)



/-! ## A concrete cover for the hyperbolic shifts -/

def offsets (P : ℕ) := Icc (-(P:ℤ)) (P:ℤ)

def fractions (Q L : ℕ) := Icc 1 Q ×ˢ offsets L

def slope (X : ℝ) (p : ℕ × ℤ) := -(p.2:ℝ) / (p.1 * X)

def angle (X : ℝ) (u : ZMod N) (k : ℤ) :=
  -(k:ℝ)*X / (N * (u.val:ℝ))

def radius (A B : ℕ) (T : ℝ) := 24*T^3 / ((A:ℝ)*B)

variable {Q L P A B : ℕ} {X Ω T ρ : ℝ}

theorem mem_offsets {k : ℤ} : k ∈ offsets P ↔ |(k:ℝ)| ≤ P := by
  rw [offsets, mem_Icc, abs_le]
  norm_cast

theorem offsets_card (P : ℕ) : (offsets P).card = 2*P+1 := by
  rw [offsets, Int.card_Icc]
  omega

theorem fractions_card (Q L : ℕ) : (fractions Q L).card = Q * (2*L+1) := by
  rw [fractions, card_product, offsets_card, Nat.card_Icc, Nat.add_sub_cancel]

private lemma line_distance {q : ℕ} {h k : ℤ} {r : ℝ} {u : ZMod N}
    (hX : 0 < X) (hu : 0 < u.val) (hq : 1 ≤ q)
    (hnear : |q * angle X u k - h| ≤ r) :
    |(k:ℝ) - slope X (q,h) * N * u.val| ≤ r * (N * (u.val:ℝ) / X) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hu' : 0 < (u.val:ℝ) := by exact_mod_cast hu
  have he : (k:ℝ) - slope X (q,h) * N * u.val =
      -((q * angle X u k - h) / q) * (N * (u.val:ℝ) / X) := by
    simp only [slope, angle]
    field_simp
    ring
  rw [he, abs_mul, abs_neg, abs_div, abs_of_pos hq₀, abs_of_pos
    (show 0 < N * (u.val:ℝ) / X by positivity)]
  exact mul_le_mul_of_nonneg_right
    ((div_le_self (abs_nonneg _) hq').trans hnear) (by positivity)

/-- The list of lines and offsets is common to every row. -/
theorem kernel_cover {s : Finset ℕ} {u : ZMod N} {k : ℤ}
    (hX : 0 < X) (hu : 0 < u.val)
    (hT : 1 ≤ T) (hA : 2*T ≤ A) (hB : 12*T^3 ≤ B) (hs : s ⊆ Icc 1 A)
    (hQ : 2*T ≤ Q) (hL : 2*T*Ω + radius A B T ≤ L)
    (hΩ : |angle X u k| ≤ Ω)
    (hP : radius A B T * (N * (u.val:ℝ) / X) + 1/2 ≤ P)
    (hlarge : 2*A*B/T < ‖kernel s B (angle X u k)‖) :
    ∃ p ∈ fractions Q L, ∃ i ∈ offsets P, (k:ZMod N) = line (slope X p) i u := by
  obtain ⟨q,hq,hq',h,hh⟩ := (kernel_alternative hT hA hB hs (angle X u k)).resolve_left
    hlarge.not_ge
  have hn : (q:ℝ) ≤ Q := hq'.trans hQ
  have hnum : |(h:ℝ)| ≤ L := by
    apply le_trans _ hL
    have hi := abs_sub_le (h:ℝ) ((q:ℝ)*angle X u k) 0
    rw [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_nonneg (show 0 ≤ (q:ℝ) by positivity)] at hi
    rw [add_comm] at hi
    have ht : 0 ≤ 2*T := by linarith
    exact hi.trans (add_le_add (mul_le_mul hq' hΩ (abs_nonneg _) ht) hh)
  have hp : (q,h) ∈ fractions Q L := mem_product.mpr
    ⟨mem_Icc.mpr ⟨hq,Nat.cast_le.mp hn⟩,mem_offsets.mpr hnum⟩
  let z := slope X (q,h) * N * u.val
  have hz : |(k:ℝ) - z| ≤ radius A B T * (N * (u.val:ℝ) / X) :=
    line_distance hX hu hq hh
  refine ⟨(q,h),hp,k - round z,mem_offsets.mpr ?_,?_⟩
  · rw [Int.cast_sub]
    exact (abs_sub_le _ z _).trans ((add_le_add hz (abs_sub_round z)).trans hP)
  · unfold line
    change (k:ZMod N) = ((round z + (k-round z):ℤ):ZMod N)
    rw [add_sub_cancel]

/-- Complex weight after evaluating the shift sum at one Fourier frequency. -/
def spectralWeight (X : ℝ) (S : ZMod N → Finset ℕ) (B : ℕ)
    (κ : ZMod N → ℤ) (u k : ZMod N) :=
  (u.val:ℂ)⁻¹ * kernel (S u) B (angle X u (κ k))

def spectralSum (X : ℝ) (f : ZMod N → ℂ) (U K : Finset (ZMod N))
    (S : ZMod N → Finset ℕ) (B : ℕ) (κ : ZMod N → ℤ) :=
  ∑ u ∈ U, ∑ k ∈ K, (mass f u k:ℂ) * spectralWeight X S B κ u k

/-- The retained rows and frequencies, with explicit strip multiplicity.
The integer lifts κ only matter on the retained frequencies. -/
theorem spectral_bound (hX : 0 < X) (hT : 1 ≤ T) (hA : 2*T ≤ A) (hB : 12*T^3 ≤ B)
    (hQ : 2*T ≤ Q) (hL : 2*T*Ω + radius A B T ≤ L)
    (hwrap : NoWrap f U) (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F)
    (hpos : ∀ u ∈ U, 0 < u.val)
    (S : ZMod N → Finset ℕ) (hs : ∀ u ∈ U, S u ⊆ Icc 1 A)
    (hρ : 0 ≤ ρ) (hsize : ∀ u ∈ U, ((S u).card:ℝ) ≤ ρ * u.val)
    (κ : ZMod N → ℤ) (hκ : ∀ k ∈ K, (κ k : ZMod N) = k)
    (hΩ : ∀ u ∈ U, ∀ k ∈ K, |angle X u (κ k)| ≤ Ω)
    (hP : ∀ u ∈ U, radius A B T * (N * (u.val:ℝ) / X) + 1/2 ≤ P)
    (hp : ∀ p ∈ fractions Q L, ∀ k, ‖hat (chirp (slope X p) f) k‖ ≤ E) :
    ‖spectralSum X f U K S B κ‖ ≤
      (2*A*B/T) * (∑ u ∈ U, (u.val:ℝ)⁻¹) * F^4 +
      ρ * B * (((Q:ℝ)*(2*L+1)) * (2*P+1) * stripEnergy E f) := by
  let b (u : ZMod N) := (u.val:ℝ)⁻¹ * (2*A*B/T)
  have ht : 0 < T := by linarith
  have hcard : ((fractions Q L).card:ℝ) * (offsets P).card =
      ((Q:ℝ)*(2*L+1)) * (2*P+1) := by
    rw [fractions_card, offsets_card]
    push_cast
    rfl
  have hsumb : ∑ u ∈ U, b u = (2*A*B/T) * ∑ u ∈ U, (u.val:ℝ)⁻¹ := by
    unfold b
    rw [← sum_mul, mul_comm]
  rw [← hcard, ← hsumb]
  apply spectral_cover hwrap hF hf hp _ b (fun _ _ => by unfold b; positivity) (by positivity)
  · intro u hu k _
    have hpu : 0 < (u.val:ℝ) := by exact_mod_cast hpos u hu
    rw [spectralWeight, norm_mul, norm_inv, Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_kernel_le _ _ _)
      (by positivity : 0 ≤ (u.val:ℝ)⁻¹)).trans
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hsize u hu) (Nat.cast_nonneg B))
      (by positivity : 0 ≤ (u.val:ℝ)⁻¹)).trans_eq
    field_simp
  · intro u hu k hk hlarge
    have hpu : 0 < (u.val:ℝ) := by exact_mod_cast hpos u hu
    rw [spectralWeight, norm_mul, norm_inv, Complex.norm_natCast] at hlarge
    have hh := kernel_cover hX (hpos _ hu) hT hA hB (hs _ hu) hQ hL (hΩ _ hu _ hk)
      (hP _ hu) (lt_of_mul_lt_mul_left hlarge (inv_nonneg.mpr hpu.le))
    rwa [hκ _ hk] at hh

#print axioms mass_le
#print axioms cover_energy
#print axioms spectral_cover
#print axioms kernel_cover
#print axioms spectral_bound

end PrimeReduction.Cyclic
end
