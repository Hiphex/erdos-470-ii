import WeightedKernel

/-!
# Spectral bound on weighted hyperbola rows

A large weighted kernel still lies on one of the finitely many strips
controlled by correlations against exact rational chirps.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {f : ZMod N → ℂ} {U K : Finset (ZMod N)}
    {F E D W : ℝ} {Q L P A B : ℕ} {X Ω ρ : ℝ} {α β : ℕ → ℝ}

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
    simp only [PrimeReduction.Cyclic.slope, angle]
    field_simp
    ring
  rw [he, abs_mul, abs_neg, abs_div, abs_of_pos hq₀, abs_of_pos
    (show 0 < N * (u.val:ℝ) / X by positivity)]
  exact mul_le_mul_of_nonneg_right
    ((div_le_self (abs_nonneg _) hq').trans hnear) (by positivity)

/-- The list of lines and offsets is common to every row. -/
theorem wKernel_cover {s : Finset ℕ} {u : ZMod N} {k : ℤ}
    (hX : 0 < X) (hu : 0 < u.val)
    (hD : 1 ≤ D)
    (hW : 1 ≤ W) (ha : ShiftWeight A W α) (hb : ShiftWeight B W β) (hA : 2*D^2 ≤ A) (hB : 12*(D^2)^3 ≤ B) (hs : s ⊆ Icc 1 A)
    (hQ : 2*D^2 ≤ Q) (hL : 2*D^2*Ω + radius A B (D^2) ≤ L)
    (hΩ : |angle X u k| ≤ Ω)
    (hP : radius A B (D^2) * (N * (u.val:ℝ) / X) + 1/2 ≤ P)
    (hlarge : 3*W*A*B/D < ‖wKernel α β s B (angle X u k)‖) :
    ∃ p ∈ fractions Q L, ∃ i ∈ offsets P, (k:ZMod N) = line (slope X p) i u := by
  obtain ⟨q,hq,hq',h,hh⟩ := (wKernel_alternative hW hD hA hB ha hb hs (angle X u k)).resolve_left
    hlarge.not_ge
  have hn : (q:ℝ) ≤ Q := hq'.trans hQ
  have hnum : |(h:ℝ)| ≤ L := by
    apply le_trans _ hL
    have hi := abs_sub_le (h:ℝ) ((q:ℝ)*angle X u k) 0
    rw [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_nonneg (show 0 ≤ (q:ℝ) by positivity)] at hi
    rw [add_comm] at hi
    have ht : 0 ≤ 2*D^2 := by positivity
    exact hi.trans (add_le_add (mul_le_mul hq' hΩ (abs_nonneg _) ht) hh)
  have hp : (q,h) ∈ fractions Q L := mem_product.mpr
    ⟨mem_Icc.mpr ⟨hq,Nat.cast_le.mp hn⟩,mem_offsets.mpr hnum⟩
  let z := slope X (q,h) * N * u.val
  have hz : |(k:ℝ) - z| ≤ radius A B (D^2) * (N * (u.val:ℝ) / X) :=
    line_distance hX hu hq hh
  refine ⟨(q,h),hp,k - round z,mem_offsets.mpr ?_,?_⟩
  · rw [Int.cast_sub]
    exact (abs_sub_le _ z _).trans ((add_le_add hz (abs_sub_round z)).trans hP)
  · unfold line
    change (k:ZMod N) = ((round z + (k-round z):ℤ):ZMod N)
    rw [add_sub_cancel]

/-- Complex weight after evaluating the shift sum at one Fourier frequency. -/
def wSpectralWeight (α β : ℕ → ℝ) (X : ℝ) (S : ZMod N → Finset ℕ) (B : ℕ)
    (κ : ZMod N → ℤ) (u k : ZMod N) :=
  (u.val:ℂ)⁻¹ * wKernel α β (S u) B (angle X u (κ k))

def wSpectralSum (α β : ℕ → ℝ) (X : ℝ) (f : ZMod N → ℂ) (U K : Finset (ZMod N))
    (S : ZMod N → Finset ℕ) (B : ℕ) (κ : ZMod N → ℤ) :=
  ∑ u ∈ U, ∑ k ∈ K, (mass f u k:ℂ) * wSpectralWeight α β X S B κ u k

/-- The retained rows and frequencies, with explicit strip multiplicity.
The integer lifts κ only matter on the retained frequencies. -/
theorem wSpectral_bound (hX : 0 < X) (hD : 1 ≤ D)
    (hW : 1 ≤ W) (ha : ShiftWeight A W α) (hb : ShiftWeight B W β) (hA : 2*D^2 ≤ A) (hB : 12*(D^2)^3 ≤ B)
    (hQ : 2*D^2 ≤ Q) (hL : 2*D^2*Ω + radius A B (D^2) ≤ L)
    (hwrap : NoWrap f U) (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F)
    (hpos : ∀ u ∈ U, 0 < u.val)
    (S : ZMod N → Finset ℕ) (hs : ∀ u ∈ U, S u ⊆ Icc 1 A)
    (hρ : 0 ≤ ρ) (hsize : ∀ u ∈ U, rowSize α β (S u) B u.val ≤ ρ)
    (κ : ZMod N → ℤ) (hκ : ∀ k ∈ K, (κ k : ZMod N) = k)
    (hΩ : ∀ u ∈ U, ∀ k ∈ K, |angle X u (κ k)| ≤ Ω)
    (hP : ∀ u ∈ U, radius A B (D^2) * (N * (u.val:ℝ) / X) + 1/2 ≤ P)
    (hp : ∀ p ∈ fractions Q L, ∀ k, ‖hat (chirp (slope X p) f) k‖ ≤ E) :
    ‖wSpectralSum α β X f U K S B κ‖ ≤
      (3*W*A*B/D) * (∑ u ∈ U, (u.val:ℝ)⁻¹) * F^4 +
      ρ * (((Q:ℝ)*(2*L+1)) * (2*P+1) * stripEnergy E f) := by
  let b (u : ZMod N) := (u.val:ℝ)⁻¹ * (3*W*A*B/D)
  have ht := zero_lt_one.trans_le hD
  have hw := zero_lt_one.trans_le hW
  have hcard : ((fractions Q L).card:ℝ) * (offsets P).card =
      ((Q:ℝ)*(2*L+1)) * (2*P+1) := by
    rw [fractions_card, offsets_card]
    push_cast
    rfl
  have hsumb : ∑ u ∈ U, b u = (3*W*A*B/D) * ∑ u ∈ U, (u.val:ℝ)⁻¹ := by
    unfold b
    rw [← sum_mul, mul_comm]
  rw [← hcard, ← hsumb]
  apply spectral_cover hwrap hF hf hp _ b (fun _ _ => by unfold b; positivity) (by positivity)
  · intro u hu k _
    exact (norm_wKernel_le α β (S u) B u.val _).trans (hsize u hu)
  · intro u hu k hk hlarge
    have hpu : 0 < (u.val:ℝ) := by exact_mod_cast hpos u hu
    rw [wSpectralWeight, norm_mul, norm_inv, Complex.norm_natCast] at hlarge
    have hh := wKernel_cover hX (hpos _ hu) hD hW ha hb hA hB (hs _ hu) hQ hL (hΩ _ hu _ hk)
      (hP _ hu) (lt_of_mul_lt_mul_left hlarge (inv_nonneg.mpr hpu.le))
    rwa [hκ _ hk] at hh

#print axioms wKernel_cover
#print axioms wSpectral_bound

end Erdos470.Elementary
end
