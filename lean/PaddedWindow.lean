import Hyperbola

/-!
# Zero padding of a real sequence on an integer window

The ordinary correlation and the quadratic exponential sums below are
indexed by natural numbers. Padding them inside a sufficiently large
cyclic group makes the Fourier estimates applicable without wraparound.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

/-- The sequence vanishes outside the window. The difference bound
includes both endpoints. -/
structure Window (X H : ℕ) (g : ℕ → ℝ) (F L : ℝ) : Prop where
  sep : H < X
  nonneg : 0 ≤ F
  diff_nonneg : 0 ≤ L
  support : ∀ x, g x ≠ 0 → x ∈ Icc (X-H) (X+H)
  size : ∀ x, |g x| ≤ F
  step : ∀ x, |g (x+1) - g x| ≤ L

def four (g : ℕ → ℝ) (x u v : ℕ) :=
  g x * g (x+u) * (g (x+v) * g (x+u+v))

def plainCorr (X H : ℕ) (g : ℕ → ℝ) (u v : ℕ) :=
  ∑ x ∈ Icc (X-H) (X+H), four g x u v

def quadWave (X H : ℕ) (g : ℕ → ℝ) (α β : ℝ) : ℂ :=
  ∑ n ∈ Icc (X-H) (X+H), (g n:ℂ) *
    phase (α * ((n:ℝ) - (↑(X-H):ℝ))^2 + β * ((n:ℝ) - (↑(X-H):ℝ)))

def pad (N X H : ℕ) (g : ℕ → ℝ) (t : ZMod N) : ℂ := (g (X-H+t.val) : ℂ)

variable {N : ℕ} [NeZero N] {X H u v : ℕ} {g : ℕ → ℝ} {F L E : ℝ}

theorem Window.zero_of_out (h : Window X H g F L) {x : ℕ}
    (hx : x ∉ Icc (X-H) (X+H)) : g x = 0 :=
  Classical.byContradiction fun hne => hx (h.support _ hne)

theorem Window.corr_large (h : Window X H g F L) (hu : 2*H < u) (v : ℕ) :
    plainCorr X H g u v = 0 := by
  refine sum_eq_zero fun x hx => ?_
  have hz : g (x+u) = 0 := by
    apply h.zero_of_out
    have hX := h.sep
    simp only [mem_Icc] at hx ⊢
    omega
  simp [four,hz]

omit [NeZero N] in
theorem Window.pad_size (h : Window X H g F L) (t : ZMod N) : ‖pad N X H g t‖ ≤ F := by
  rw [pad, Complex.norm_real, Real.norm_eq_abs]
  exact h.size _

omit [NeZero N] in
theorem Window.pad_support (h : Window X H g F L) (t : ZMod N) (ht : pad N X H g t ≠ 0) :
    t.val ≤ 2*H := by
  have h₀ : g (X-H+t.val) ≠ 0 := fun he => ht (by simp [pad,he])
  have h₁ := mem_Icc.mp (h.support _ h₀)
  omega

theorem add_val {t : ZMod N} {u : ℕ} (h : t.val + u < N) :
    (t+(u:ZMod N)).val = t.val + u := by
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using ZMod.val_natCast_of_lt h

theorem Window.pad_diff (h : Window X H g F L) (hN : 2*H+1 < N) (t : ZMod N) :
    ‖diff (pad N X H g) t‖ ≤ L := by
  have hX := h.sep
  rw [diff, pad, pad, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases ht : t.val+1 < N
  · have he : (t+1).val = t.val+1 := by simpa only [Nat.cast_one] using add_val ht
    rw [he, ← Nat.add_assoc]
    exact h.step _
  · have he : t.val+1 = N := by have := t.val_lt; omega
    have ht₀ : t+1 = 0 := by
      have hz := congrArg (fun n : ℕ => (n : ZMod N)) he
      simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_self] using hz
    have hout : g (X-H+t.val) = 0 := h.zero_of_out (by rw [mem_Icc]; omega)
    have hlo : g (X-H-1) = 0 := h.zero_of_out (by rw [mem_Icc]; omega)
    have hstep := h.step (X-H-1)
    rw [hlo, show X-H-1+1 = X-H by omega] at hstep
    simpa only [ht₀, ZMod.val_zero, Nat.add_zero, hout] using hstep

private lemma pad_sum (hX : H < X) (hN : 2*H < N)
    (f : ZMod N → ℂ) (G : ℕ → ℂ)
    (hs : ∀ t, f t ≠ 0 → t.val ≤ 2*H)
    (he : ∀ t : ZMod N, t.val ≤ 2*H → f t = G (X-H+t.val)) :
    (∑ t : ZMod N, f t) = ∑ n ∈ Icc (X-H) (X+H), G n := by
  rw [← sum_filter_of_ne (p := fun t : ZMod N => t.val ≤ 2*H) (fun t _ => hs t)]
  apply sum_bij' (fun t _ => X-H+t.val)
    (fun n _ => ((n-(X-H):ℕ):ZMod N))
  · intro t ht
    rw [mem_Icc]
    have h := (mem_filter.mp ht).2
    omega
  · intro n hn
    have h := mem_Icc.mp hn
    simp only [mem_filter, mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro t _
    simp only [Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]
  · intro n hn
    have h := mem_Icc.mp hn
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · exact fun t ht => he t (mem_filter.mp ht).2

theorem Window.corr_pad (h : Window X H g F L) (hN : 2*H+u+v < N) :
    (plainCorr X H g u v : ℂ) =
      N * corr (pair (pad N X H g) u) (pair (pad N X H g) u) v := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [corr, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, plainCorr, Complex.ofReal_sum]
  symm
  apply pad_sum h.sep (by omega)
  · intro t ht
    apply h.pad_support t
    intro hz
    apply ht
    simp [pair, hz]
  · intro t ht
    have hv := add_val (u := v) (by omega : t.val + v < N)
    have hu := add_val (u := u) (by omega : t.val + u < N)
    have huv := add_val (t := t+(v:ZMod N)) (u := u) (by omega)
    simp only [pair, pad, hv, hu, huv, four, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [show X-H+(t.val+v+u) = X-H+t.val+u+v by omega]
    simp only [Nat.add_assoc]



/-- The chirped coefficient is the ordinary quadratic sum with origin
at the left endpoint divided by the cyclic group order. -/
theorem Window.hat_pad (h : Window X H g F L) (hN : 2*H < N)
    (x : ℝ) (k : ZMod N) :
    hat (chirp x (pad N X H g)) k =
    (N:ℂ)⁻¹ * quadWave X H g (x/2) (-(k.valMinAbs:ℝ)/N) := by
  rw [hat_apply, quadWave]
  congr 1
  apply pad_sum h.sep hN
  · intro t ht
    apply h.pad_support t
    intro hz
    exact ht (by simp [chirp, hz])
  · intro t _
    have hc := char_neg_mul t k.valMinAbs
    rw [ZMod.coe_valMinAbs] at hc
    rw [hc, chirp, pad, mul_left_comm, ← phase_add]
    congr 2
    rw [Nat.cast_add]
    ring

/-- A sufficient input using arbitrary real phases on the original window. -/
theorem Window.central_of_quadWave (h : Window X H g F L) (hN : 2*H < N)
    (p : Parameters)
    (hw : ∀ α β : ℝ, |α| ≤ p.num/(2*(X:ℝ)) → |β| ≤ p.chirpFreq/N →
      ‖quadWave X H g α β‖ ≤ N * E) :
    CentralBound p X (pad N X H g) E := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by have := h.sep; omega)
  intro q hq k hk
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  have hq₀ : (1:ℝ) ≤ q.1 := by exact_mod_cast (mem_Icc.mp hq₁).1
  have hα : |slope X q / 2| ≤ p.num/(2*(X:ℝ)) := by
    rw [Cyclic.slope, abs_div, abs_div, abs_neg, abs_of_pos (show 0 < q.1*(X:ℝ) by positivity),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    field_simp
    have hq' := mem_offsets.mp hq₂
    nlinarith [mul_le_mul_of_nonneg_right hq₀ (Nat.cast_nonneg (α := ℝ) p.num)]
  have hβ : |-(k.valMinAbs:ℝ)/N| ≤ p.chirpFreq/N := by
    rw [abs_div, abs_neg, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (mem_band.mp hk) hn.le
  rw [h.hat_pad hN, norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (hw _ _ hα hβ) (inv_nonneg.mpr hn.le)).trans_eq
  exact inv_mul_cancel_left₀ hn.ne' _

#print axioms Window.pad_diff
#print axioms Window.corr_pad
#print axioms Window.hat_pad
#print axioms Window.central_of_quadWave

end PrimeReduction.Lattice
end
