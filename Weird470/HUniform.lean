module

public import Weird470.HMangoldt
public import Weird470.ProdStrict

/-!
# Uniformity on moving intervals

First concatenate fixed short intervals. An approximation by finitely many
endpoints, using Mertens on the displaced strips, then yields uniformity
for the arbitrary endpoints needed in the bilinear form.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

def WaveEstimate (q : ℕ) (C t D a b ε : ℝ) (X : ℕ) : Prop :=
  ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
    ‖waveSum X a b ξ u‖ ≤ D*(b-a)+ε

def FixedWave (q : ℕ) (C t D a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, WaveEstimate q C t D a b ε X

def UniformWave (q : ℕ) (C t D B ε : ℝ) (X : ℕ) : Prop :=
  ∀ a b : ℝ, a ≤ b → b ≤ B → WaveEstimate q C t D a b ε X

def Slope (q : ℕ) (C t D : ℝ) : Prop :=
  ∀ B ε : ℝ, 0 < B → 0 < ε → ∀ᶠ X : ℕ in atTop, UniformWave q C t D B ε X

variable {q X : ℕ} {C t D a b c B ε : ℝ} {ξ : ℕ → ℂ}

theorem wave_add (hx : 1 ≤ (X:ℝ)) (hab : a ≤ b) (hbc : b ≤ c) (ξ : ℕ → ℂ) (u : ℝ) :
    waveSum X a b ξ u + waveSum X b c ξ u = waveSum X a c ξ u :=
  band_split _ hx hab hbc

theorem WaveEstimate.append (h₁ : WaveEstimate q C t D a b ε X)
    {ε' : ℝ} (h₂ : WaveEstimate q C t D b c ε' X)
    (hx : 1 ≤ (X:ℝ)) (hab : a ≤ b) (hbc : b ≤ c) :
    WaveEstimate q C t D a c (ε+ε') X := by
  intro ξ hξ u ht hu
  rw [← wave_add hx hab hbc ξ u]
  exact (norm_add_le _ _).trans ((add_le_add (h₁ ξ hξ u ht hu)
    (h₂ ξ hξ u ht hu)).trans_eq (by ring))

theorem FixedWave.append (h₁ : FixedWave q C t D a b) (h₂ : FixedWave q C t D b c)
    (hab : a ≤ b) (hbc : b ≤ c) :
    FixedWave q C t D a c := by
  intro ε he
  filter_upwards [h₁ _ (half_pos he),h₂ _ (half_pos he),eventually_ge_atTop 1]
    with X h₁ h₂ hX
  simpa only [add_halves] using h₁.append h₂ (by exact_mod_cast hX) hab hbc

@[simp] theorem wave_self (X : ℕ) (a u : ℝ) (ξ : ℕ → ℂ) : waveSum X a a ξ u = 0 := by
  simp [waveSum,band]

theorem fixed_self (q : ℕ) (C t D a : ℝ) : FixedWave q C t D a a := by
  intro ε he
  exact Eventually.of_forall (fun X ξ _ u _ _ => by simp [he.le])

private theorem fixed_from_short {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ a b : ℝ, 0 < a → a < b → b-a ≤ θ*a → FixedWave q C t D a b)
    (ha : 0 < a) (hab : a < b) : FixedWave q C t D a b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(θ*a))
  have hp : 0 < (n:ℝ) := (div_pos (sub_pos.mpr hab) (by positivity)).trans hn
  let r := (b-a)/n
  have hr : 0 < r := div_pos (sub_pos.mpr hab) hp
  have hr' : r ≤ θ*a := (div_le_iff₀ hp).mpr (by linarith [(div_lt_iff₀ (by positivity)).mp hn])
  have H (k : ℕ) : FixedWave q C t D a (a+k*r) := by
    induction k with
    | zero => simpa using fixed_self q C t D a
    | succ k ih =>
      have h₀ : a ≤ a+k*r := le_add_of_nonneg_right (by positivity)
      have h₁ : a+k*r < a+(k.succ:ℝ)*r := by rw [Nat.cast_succ]; linarith
      have h₂ : a+(k.succ:ℝ)*r-(a+k*r) ≤ θ*(a+k*r) := by
        rw [Nat.cast_succ]
        linarith [mul_le_mul_of_nonneg_left h₀ hθ.le]
      exact ih.append (h _ _ (ha.trans_le h₀) h₁ h₂) h₀ h₁.le
  simpa only [r, mul_div_cancel₀ _ hp.ne',add_sub_cancel] using H n


private theorem fixed_from_positive (hd : 0 ≤ D)
    (h : ∀ a b : ℝ, 0 < a → a < b → FixedWave q C t D a b)
    (ha : 0 ≤ a) (hab : a ≤ b) : FixedWave q C t D a b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact fixed_self _ _ _ _ _
  rcases ha.eq_or_lt with rfl | ha
  · intro ε he
    let r := min (ε/4) (b/2)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have hr' : r < b := (min_le_right _ _).trans_lt (by linarith)
    filter_upwards [h r b hr hr' _ (half_pos he),band_control (by positivity : 0 < ε/4)]
      with X h₁ h₂
    intro ξ hξ u ht hu
    rw [← wave_add h₂.base.le hr.le hr'.le]
    exact (norm_add_le _ _).trans ((add_le_add (h₂.wave hξ hr.le u)
      (h₁ ξ hξ u ht hu)).trans (by
      linarith only [mul_nonneg hd hr.le,show r ≤ ε/4 from min_le_left _ _]))
  exact h _ _ ha hab

private theorem wave_shift (hx : 1 ≤ (X:ℝ)) {a' b' : ℝ}
    (ha : a' ≤ a) (hb : b' ≤ b) (hab : a ≤ b) (hab' : a' ≤ b') (ξ : ℕ → ℂ) (u : ℝ) :
    waveSum X a b ξ u =
      waveSum X a' b' ξ u + waveSum X b' b ξ u - waveSum X a' a ξ u := by
  rw [wave_add hx hab' hb,← wave_add hx ha hab,add_sub_cancel_left]

theorem BandControl.displace (h : BandControl X ε) {a' b' : ℝ}
    (ha : a' ≤ a) (hb : b' ≤ b) (hab : a ≤ b) (hab' : a' ≤ b')
    (hξ : Twist q ξ) (u : ℝ) :
    ‖waveSum X a b ξ u - waveSum X a' b' ξ u‖ ≤ (b-b'+ε) + (a-a'+ε) := by
  rw [wave_shift h.base.le ha hb hab hab' ξ u, sub_right_comm,add_sub_cancel_left]
  exact (norm_sub_le _ _).trans (add_le_add (h.wave hξ hb u) (h.wave hξ ha u))

private theorem grid_near (ha : 0 ≤ a) (he : 0 < ε) :
    (⌊a/ε⌋₊:ℝ)*ε ≤ a ∧ a ≤ (⌊a/ε⌋₊:ℝ)*ε + ε :=
  ⟨(le_div_iff₀ he).mp (Nat.floor_le (by positivity)),
    by linarith [(div_lt_iff₀ he).mp (Nat.lt_floor_add_one (a/ε))]⟩

private theorem wave_grid (hd : 0 ≤ D) (hd' : D ≤ 1) (he : 0 < ε)
    (hc : BandControl X ε)
    (h : ∀ i ∈ Icc 0 ⌊B/ε⌋₊, ∀ j ∈ Icc i ⌊B/ε⌋₊,
      WaveEstimate q C t D (i*ε) (j*ε) ε X)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B) :
    WaveEstimate q C t D a b (6*ε) X := by
  intro ξ hξ u ht hu
  have ha' := grid_near ha he
  have hb' := grid_near (ha.trans hab) he
  have hi := Nat.floor_mono (div_le_div_of_nonneg_right hab he.le)
  have hj := Nat.floor_mono (div_le_div_of_nonneg_right hb he.le)
  have h₁ := h _ (mem_Icc.mpr ⟨Nat.zero_le _,hi.trans hj⟩)
    _ (mem_Icc.mpr ⟨hi,hj⟩) ξ hξ u ht hu
  have h₂ := hc.displace ha'.1 hb'.1 hab
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) he.le) hξ u
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₁).trans (by
    linarith only [ha'.1,ha'.2,hb'.1,hb'.2,mul_le_mul_of_nonneg_right hd' he.le,
      mul_le_mul_of_nonneg_left
        (show (⌊b/ε⌋₊:ℝ)*ε-(⌊a/ε⌋₊:ℝ)*ε ≤ b-a+ε by linarith) hd]))


theorem slope_of_fixed (hd : 0 ≤ D) (hd' : D ≤ 1)
    (h : ∀ a b : ℝ, 0 < a → a < b → FixedWave q C t D a b) :
    Slope q C t D := by
  intro B ε _ he
  let r := ε/6
  have hr : 0 < r := by unfold r; positivity
  have hg : ∀ᶠ X : ℕ in atTop,
      ∀ i ∈ Icc 0 ⌊B/r⌋₊, ∀ j ∈ Icc i ⌊B/r⌋₊,
        WaveEstimate q C t D (i*r) (j*r) r X := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro j hj
    exact fixed_from_positive hd h (by positivity) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_Icc.mp hj).1) hr.le) _ hr
  filter_upwards [hg,band_control hr] with X hg hc
  intro a b hab hb
  have h₀ (x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) :
      WaveEstimate q C t D x b ε X := by
    simpa only [show 6*r = ε by unfold r; ring] using wave_grid hd hd' hr hc hg hx hxb hb
  rcases le_total 0 a with ha | ha
  · exact h₀ a ha hab
  intro ξ hξ u ht hu
  rcases le_total b 0 with hb | hb
  · rw [waveSum,band_nonpos_sum hc.base (by simp) hb,norm_zero]
    exact add_nonneg (mul_nonneg hd (sub_nonneg.mpr hab)) he.le
  · rw [waveSum,band_start_zero hc.base (by simp) ha hb]
    exact (h₀ 0 le_rfl hb ξ hξ u ht hu).trans
      (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ha) hd) le_rfl)

theorem slope_of_narrow (hd : 0 ≤ D) (hd' : D ≤ 1)
    (h : ∀ η : ℝ, 0 < η → ∃ θ : ℝ, 0 < θ ∧
      ∀ a b : ℝ, 0 < a → a < b → b-a ≤ θ*a → FixedWave q C t (D+η) a b) :
    Slope q C t D := by
  apply slope_of_fixed hd hd'
  intro a b ha hab ε he
  let η := ε/2/(b-a)
  have hη : 0 < η := div_pos (half_pos he) (sub_pos.mpr hab)
  obtain ⟨θ,hθ,h₁⟩ := h η hη
  have h₂ := fixed_from_short hθ h₁ ha hab _ (half_pos he)
  have h₃ : (D+η)*(b-a)+ε/2 = D*(b-a)+ε := by
    unfold η
    rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  exact h₂.mono (fun X hX ξ hξ u ht hu => (hX ξ hξ u ht hu).trans_eq h₃)

theorem slope_strict (hq : 0 < q) (C : ℝ) (ht : 0 < t) :
    ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ Slope q C t D := by
  obtain ⟨D,hd,hd',h⟩ := prime_strict hq C ht
  refine ⟨D,hd,hd',slope_of_fixed hd hd'.le ?_⟩
  intro a b ha hab
  refine fixed_from_short (θ := 1) zero_lt_one ?_ ha hab
  intro x y hx hxy hxy' ε he
  filter_upwards [h x y hx hxy (by linarith) _ (half_pos he),band_control (half_pos he)]
    with X hX hc
  intro ξ hξ u ht hu
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add
    (wave_prime hc hξ hx.le hxy.le u) (hX ξ hξ u ht hu)).trans_eq (by ring))

end Erdos470.Elementary
end
