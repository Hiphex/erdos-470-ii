import Std

/-!
Finite arithmetic for the primitive weird construction.

The prime distribution problem is separate. The finite
theorem primitive_weird requires two primes in the explicit window below.
All numbers are natural. The phase inequalities encode the open interval
(1/5, 1/4) for the fractional part of w²/X, with j its integer part.
-/

namespace PrimitiveWeird

structure Window (X p q t u w j : Nat) : Prop where
  positive : 0 < X
  left : p + t = X
  right : q = X + u
  lower : u ≤ w
  upper : w ≤ t
  linear : 100 * t ≤ X
  spread : 100 * ((t-u) * t) ≤ X
  cubic : 100 * (t*t*t) ≤ X*X
  phaseLo : 5 * (j*X) + X < 5 * (w*w)
  phaseHi : 4 * (w*w) < 4 * (j*X) + X

def excess (s t u : Nat) : Nat := s + s*(t-u) + t*u

section Arithmetic

variable {X s p q t u w j : Nat}

theorem Window.t_pos (h : Window X p q t u w j) : 0 < t := by
  have h1 := h.phaseLo
  have h2 := h.upper
  by_cases ht : t = 0
  · have : w = 0 := by omega
    simp [this] at h1
  · omega

/-- The error budget for c and for the excess itself. -/
theorem Window.excess_times (h : Window X p q t u w j) (hs : 2*s = X) :
    100 * (excess s t u * t) ≤ 2 * (X*X) := by
  have h1 := Nat.mul_le_mul_left s h.linear
  have h2 := Nat.mul_le_mul_left s h.spread
  have h3 := h.cubic
  have h4 := Nat.mul_le_mul_right t (Nat.mul_le_mul_left t (Nat.le_trans h.lower h.upper))
  have h5 := congrArg (fun z => z*X) hs
  unfold excess
  grind only

theorem Window.excess_small (h : Window X p q t u w j)
    (hs : 2*s = X) {m : Nat} (hm : s+1 = 2*m) :
    excess s t u < m*p := by
  have h1 := h.excess_times hs
  have h2 := Nat.le_mul_of_pos_right (excess s t u) h.t_pos
  have h3 : X ≤ 4*m := by omega
  have h4 : X ≤ 2*p := by
    have := h.linear
    have := h.left
    omega
  have h5 := Nat.mul_le_mul h3 h4
  have h6 := Nat.mul_pos h.positive h.positive
  grind only

theorem Window.coeff (h : Window X p q t u w j)
    (hs : 2*s = X) {c : Nat} (hc : c*q ≤ excess s t u) :
    100 * (c*t) ≤ 2*X := by
  have h1 := h.excess_times hs
  have h2 := Nat.mul_le_mul_right t
    (Nat.le_trans (Nat.mul_le_mul_left c (show X ≤ q by have := h.right; omega)) hc)
  apply Nat.le_of_mul_le_mul_right _ h.positive
  grind only

theorem Window.phase_shift (h : Window X p q t u w j) :
    100 * (j*t) ≤ X := by
  have h1 := h.phaseLo
  have h2 := Nat.mul_le_mul h.upper h.upper
  have h3 := Nat.mul_le_mul_right t (show j*X ≤ t*t by omega)
  have h4 := h.cubic
  apply Nat.le_of_mul_le_mul_right _ h.positive
  grind only

/-- The lower bound is uniform over the entire possible range of c. -/
theorem Window.residue_lo (h : Window X p q t u w j)
    {v c : Nat} (hu : u ≤ v) (hv : v ≤ t) (hc : 100 * (c*t) ≤ 2*X) :
    j*p + 2*(c*v) < t*v := by
  have h1 := h.phaseLo
  have h2 := h.spread
  have h3 := Nat.mul_le_mul_left j (show p ≤ X by have := h.left; omega)
  have h4 := Nat.mul_le_mul_left c hv
  have h5 := Nat.mul_le_mul h.upper (show w ≤ v + (t-u) by have := h.upper; omega)
  grind only

theorem Window.residue_hi (h : Window X p q t u w j) (hs : 2*s = X)
    {v : Nat} (hv : v ≤ t) : s + t*v < (j+1)*p := by
  have h1 := h.phaseHi
  have h2 := h.spread
  have h3 := h.linear
  have h4 := h.phase_shift
  have h5 := h.left
  have ht : t ≤ w + (t-u) := by have := h.lower; omega
  have h6 := Nat.mul_le_mul_left t hv
  have h7 := Nat.mul_le_mul_right t ht
  have h8 := Nat.mul_le_mul_left w ht
  have h9 := Nat.mul_le_mul_left (t-u) h.upper
  have h10 := congrArg (fun z => j*z) h5
  grind only

/-- If t-u=2d and v=u+d then the reduction modulo p is an exact identity. -/
theorem excess_identity {d v : Nat} (hs : 2*s = X) (hp : p+t = X)
    (hd : t-u = 2*d) (hv : v = u+d) :
    excess s t u = s + t*v + d*p := by
  have h1 := congrArg (fun z => d*z) hp
  have h2 := congrArg (fun z => d*z) hs
  unfold excess
  grind only

/-- No nonnegative a,b,c with a ≤ s can represent the excess. -/
theorem no_representation (h : Window X p q t u w j)
    (hs : 2*s = X) (heven : (t-u) % 2 = 0)
    {a b c : Nat} (ha : a ≤ s) (hrep : excess s t u = a + b*p + c*q) : False := by
  let d := (t-u)/2
  let v := u+d
  have hut := Nat.le_trans h.lower h.upper
  have hd : t-u = 2*d := by unfold d; omega
  have hu : u ≤ v := by unfold v; omega
  have hv : v ≤ t := by unfold v; omega
  have hq : q = p + 2*v := by
    have := h.left
    have := h.right
    unfold v
    omega
  have h1 := h.residue_lo hu hv (h.coeff hs (show c*q ≤ excess s t u by omega))
  have h2 := h.residue_hi hs hv
  have h3 := excess_identity hs h.left hd (show v = u+d from rfl)
  have h4 : s + t*v + d*p = a + (b+c)*p + 2*(c*v) := by
    rw [← h3, hrep, hq]
    grind only
  by_cases hbc : b+c ≤ j+d
  · have := Nat.mul_le_mul_right p hbc
    rw [Nat.add_mul j d] at this
    omega
  · have := Nat.mul_le_mul_right p (show (j+1)+d ≤ b+c by omega)
    rw [Nat.add_mul (j+1) d] at this
    omega

end Arithmetic

#print axioms no_representation

/-! Divisor sums and the four disjoint blocks of divisors. -/

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def divisors (n : Nat) : List Nat :=
  (List.range (n+1)).filter (fun d => decide (d ∣ n))

def sigma (n : Nat) : Nat := (divisors n).sum

def Representable (n : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ (∀ d ∈ xs, d ∣ n ∧ d < n) ∧ xs.sum = n

def IsPrimitiveWeird (n : Nat) : Prop :=
  2*n < sigma n ∧ ¬ Representable n ∧ ∀ d, d ∣ n → d < n → sigma d < 2*d

structure Enumerates (n : Nat) (ds : List Nat) : Prop where
  nodup : ds.Nodup
  mem : ∀ d, d ∈ ds ↔ d ∣ n

variable {n p q m d : Nat} {ds : List Nat}

theorem canonical (hn : 0 < n) : Enumerates n (divisors n) := by
  constructor
  · exact List.Nodup.sublist List.filter_sublist List.nodup_range
  · intro d
    simp only [divisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun hd => ⟨Nat.lt_succ_of_le
      (Nat.le_of_dvd hn hd), hd⟩⟩

theorem Enumerates.total (h : Enumerates n ds) (hn : 0 < n) : ds.sum = sigma n := by
  have hc := canonical hn
  apply List.Perm.sum_nat
  exact (List.perm_ext_iff_of_nodup h.nodup hc.nodup).mpr fun d =>
    (h.mem d).trans (hc.mem d).symm

theorem Prime.coprime (hp : Prime p) (hd : ¬p ∣ n) : Nat.Coprime p n := by
  rcases hp.2 _ (Nat.gcd_dvd_left p n) with h | h
  · exact h
  · exact False.elim (hd (h ▸ Nat.gcd_dvd_right p n))

theorem Prime.odd (hp : Prime p) (h2 : 2 < p) : p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  · omega

theorem nodup_scaled (hp : 0 < p) (h : ds.Nodup) : (ds.map (p * ·)).Nodup := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hmem
    exact h.1 ((Nat.mul_left_cancel hp he) ▸ hx)

theorem sum_scaled (ds : List Nat) (p : Nat) : (ds.map (p * ·)).sum = p * ds.sum := by
  induction ds with
  | nil => simp
  | cons a ds ih => simp [Nat.mul_add, ih]

def adjoin (p : Nat) (ds : List Nat) : List Nat := ds ++ ds.map (p * ·)

theorem Enumerates.adjoin_prime (h : Enumerates n ds) (hp : Prime p) (hd : ¬p ∣ n) :
    Enumerates (n*p) (adjoin p ds) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨h.nodup, nodup_scaled (by have := hp.1; omega) h.nodup, ?_⟩
    intro a ha b hb he
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hb
    have hpa : p ∣ a := ⟨x, he.trans hx.symm⟩
    exact hd (Nat.dvd_trans hpa ((h.mem a).mp ha))
  · intro a
    rw [adjoin, List.mem_append, h.mem, List.mem_map]
    constructor
    · rintro (ha | ⟨x, hx, rfl⟩)
      · exact Nat.dvd_mul_right_of_dvd ha p
      · rw [Nat.mul_comm n p]
        exact Nat.mul_dvd_mul_left p ((h.mem x).mp hx)
    · intro ha
      obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp ha
      rcases hp.2 _ hy with rfl | rfl
      · exact Or.inl (by simpa using hx)
      · exact Or.inr ⟨x, (h.mem x).mpr hx, Nat.mul_comm _ _⟩

theorem sum_adjoin (p : Nat) (ds : List Nat) :
    (adjoin p ds).sum = (1+p)*ds.sum := by
  rw [adjoin, List.sum_append, sum_scaled, Nat.add_mul, Nat.one_mul]

/-- Set difference as a sum identity for arbitrary duplicate-free lists. -/
theorem sum_complement {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup)
    (hsub : ∀ d ∈ xs, d ∈ ys) :
    xs.sum + (ys.filter fun x => decide (x ∉ xs)).sum = ys.sum := by
  rw [← List.sum_append]
  apply List.Perm.sum_nat
  have hcat : (xs ++ ys.filter (fun x => decide (x ∉ xs))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hx, List.Nodup.sublist List.filter_sublist hy, ?_⟩
    intro a ha b hb he
    have hb' : b ∉ xs := of_decide_eq_true (List.mem_filter.mp hb).2
    exact hb' (he ▸ ha)
  apply (List.perm_ext_iff_of_nodup hcat hy).mpr
  intro a
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases ha : a ∈ xs
  · exact ⟨fun _ => hsub a ha, fun _ => Or.inl ha⟩
  · exact ⟨fun h => (h.resolve_left ha).1, fun h => Or.inr ⟨h, ha⟩⟩

theorem filter_le (ds : List Nat) (f : Nat → Bool) : (ds.filter f).sum ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    rw [List.filter_cons, List.sum_cons]
    split
    · rw [List.sum_cons]
      omega
    · omega

/-- Complementing a representation inside all divisors after including n. -/
theorem excess_subset {E : Nat} (h : Enumerates n ds)
    (ht : ds.sum = 2*n + E) (hr : Representable n) :
    ∃ f : Nat → Bool, (ds.filter f).sum = E := by
  obtain ⟨xs, hx, hproper, hxsum⟩ := hr
  have hnx : (n :: xs).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun hmem => Nat.lt_irrefl n (hproper n hmem).2, hx⟩
  have hsub : ∀ d ∈ n :: xs, d ∈ ds := by
    intro d hd
    apply (h.mem d).mpr
    rcases List.mem_cons.mp hd with rfl | hm
    · exact Nat.dvd_refl _
    · exact (hproper d hm).1
  have hs := sum_complement hnx h.nodup hsub
  rw [List.sum_cons, hxsum] at hs
  exact ⟨fun x => decide (x ∉ n :: xs), by omega⟩

/-- Splitting an arbitrary selection in the four blocks. The pq block
has zero weight whenever the selected sum is less than pq. -/
theorem split_subset {E : Nat} {f : Nat → Bool}
    (h : ((adjoin q (adjoin p ds)).filter f).sum = E) (hE : E < p*q) :
    ∃ a b c : Nat, a ≤ ds.sum ∧ E = a + b*p + c*q := by
  simp only [adjoin, List.map_append, List.filter_append, List.sum_append,
    List.filter_map, sum_scaled] at h
  let a := (ds.filter f).sum
  let b := (ds.filter (f ∘ (p * ·))).sum
  let c := (ds.filter (f ∘ (q * ·))).sum
  let k := (ds.filter (f ∘ (q * ·) ∘ (p * ·))).sum
  have h1 : a + p*b + (q*c + q*(p*k)) = E := h
  have hk : k = 0 := by
    by_cases hz : k = 0
    · exact hz
    have h2 := Nat.le_mul_of_pos_right (p*q) (show 0 < k by omega)
    grind only
  refine ⟨a, b, c, filter_le ds f, ?_⟩
  rw [hk, Nat.mul_zero, Nat.mul_zero, Nat.add_zero] at h1
  rw [← h1, Nat.mul_comm p b, Nat.mul_comm q c]

#print axioms split_subset

/-! Primitivity by an omitted divisor. -/

/-- If k = n/d and some divisor z of n greater than the excess is
not divisible by k, then d is deficient. -/
theorem deficient_of_omission {k z E : Nat} (hn : 0 < n) (hk : n = k*d)
    (hσ : sigma n = 2*n + E) (hz : z ∣ n) (hle : E < z) (hmiss : ¬ k ∣ z) :
    sigma d < 2*d := by
  have hk0 := Nat.pos_of_dvd_of_pos (show k ∣ n from ⟨d, hk⟩) hn
  have hd0 := Nat.pos_of_dvd_of_pos (show d ∣ n from ⟨k, hk.trans (Nat.mul_comm _ _)⟩) hn
  have hc := canonical hn
  have hlist : (z :: (divisors d).map (k * ·)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, nodup_scaled hk0 (canonical hd0).nodup⟩
    intro hzmem
    obtain ⟨v, _, he⟩ := List.mem_map.mp hzmem
    exact hmiss ⟨v, he.symm⟩
  have hsub : ∀ x ∈ z :: (divisors d).map (k * ·), x ∈ divisors n := by
    intro x hx
    apply (hc.mem x).mpr
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    rw [hk]
    exact Nat.mul_dvd_mul_left k (((canonical hd0).mem v).mp hv)
  have hsum := sum_complement hlist hc.nodup hsub
  rw [List.sum_cons, sum_scaled] at hsum
  change z + k * sigma d + _ = sigma n at hsum
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  rw [Nat.mul_left_comm k 2 d, ← hk]
  omega

/-- For k > 1, at least one of pq, mp and mq is not divisible by k. -/
theorem missing {k : Nat} (hk : 1 < k) (hp : Prime p) (hq : Prime q)
    (hpq : ¬p ∣ m*q) (hqp : ¬q ∣ m*p) :
    ¬k ∣ p*q ∨ ¬k ∣ m*p ∨ ¬k ∣ m*q := by
  by_cases h : k ∣ p*q
  · obtain ⟨x, y, hx, hy, he⟩ := Nat.dvd_mul.mp h
    rcases hp.2 x hx with rfl | rfl
    · rcases hq.2 y hy with rfl | rfl
      · simp at he
        omega
      · rw [Nat.one_mul] at he
        exact Or.inr (Or.inl (he ▸ hqp))
    · have : x ∣ k := ⟨y, he.symm⟩
      exact Or.inr (Or.inr fun hdiv => hpq (Nat.dvd_trans this hdiv))
  · exact Or.inl h

theorem all_deficient {E : Nat} (hn : 0 < m*p*q)
    (hp : Prime p) (hq : Prime q) (hpq : ¬p ∣ m*q) (hqp : ¬q ∣ m*p)
    (hσ : sigma (m*p*q) = 2*(m*p*q) + E)
    (he₁ : E < p*q) (he₂ : E < m*p) (he₃ : E < m*q) :
    ∀ d, d ∣ m*p*q → d < m*p*q → sigma d < 2*d := by
  intro d hdiv hlt
  obtain ⟨k, hk⟩ := hdiv
  have hkd := hk.trans (Nat.mul_comm d k)
  have hk0 := Nat.pos_of_dvd_of_pos (show k ∣ m*p*q from ⟨d, hkd⟩) hn
  have hk1 : 1 < k := by
    by_cases h : k = 1
    · rw [h, Nat.mul_one] at hk
      omega
    · omega
  rcases missing hk1 hp hq hpq hqp with h | h | h
  · apply deficient_of_omission hn hkd hσ _ he₁ h
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_left _ _
  · exact deficient_of_omission hn hkd hσ (Nat.dvd_mul_right _ _) he₂ h
  · apply deficient_of_omission hn hkd hσ _ he₃ h
    rw [Nat.mul_right_comm m p q]
    exact Nat.dvd_mul_right _ _

/-! Assembling the finite theorem. -/

/-- The identity for the excess, with every subtraction justified by u ≤ t. -/
theorem total_identity {s t u X : Nat} (hm : s+1 = 2*m) (hs : 2*s = X)
    (hp : p+t = X) (hq : q = X+u) (hut : u ≤ t) :
    (1+q)*((1+p)*s) = 2*(m*p*q) + excess s t u := by
  have hl : t-u+u = t := Nat.sub_add_cancel hut
  have h1 := congrArg (fun z => z*(p*q)) hm
  have h2 := congrArg (fun z => z*s) hl
  have h3 := congrArg (fun z => z*s) hp
  have h4 := congrArg (fun z => z*u) hp
  have h5 := congrArg (fun z => z*p) hs
  have h6 := congrArg (fun z => z*u) hs
  unfold excess
  grind only

theorem fresh_prime (hp : Prime p) (hq : Prime q)
    (hm : 0 < m) (hmp : m < p) (hpq : p < q) :
    ¬p ∣ m ∧ ¬p ∣ m*q ∧ ¬q ∣ m*p := by
  have hp0 := hp.1
  have hnpm : ¬p ∣ m := fun h => Nat.not_le_of_lt hmp (Nat.le_of_dvd hm h)
  have hnqm : ¬q ∣ m := fun h => Nat.not_le_of_lt (Nat.lt_trans hmp hpq)
    (Nat.le_of_dvd hm h)
  refine ⟨hnpm, ?_, ?_⟩
  · intro h
    have hd := (hp.coprime hnpm).dvd_of_dvd_mul_left h
    rcases hq.2 p hd with h | h <;> omega
  · intro h
    have hd := (hq.coprime hnqm).dvd_of_dvd_mul_left h
    exact Nat.not_le_of_lt hpq (Nat.le_of_dvd (by omega) hd)

/-- Finite version of the construction. No primality search or analytic
statement about how often the window is occupied is part of this theorem. -/
theorem primitive_weird {X t u w j : Nat}
    (hm : sigma m + 1 = 2*m) (hs : 2*sigma m = X)
    (hp : Prime p) (hq : Prime q) (h : Window X p q t u w j) :
    IsPrimitiveWeird (m*p*q) := by
  have hx := h.positive
  have ht := h.t_pos
  have hl := h.left
  have hr := h.right
  have hlin := h.linear
  have hmp : m < p := by omega
  have hpq : p < q := by omega
  have hm0 : 0 < m := by omega
  have hn := Nat.mul_pos (Nat.mul_pos hm0 (show 0 < p by omega)) (show 0 < q by omega)
  obtain ⟨hnpm, hpmq, hqmp⟩ := fresh_prime hp hq hm0 hmp hpq
  have hd := ((canonical hm0).adjoin_prime hp hnpm).adjoin_prime hq hqmp
  have htots : (adjoin q (adjoin p (divisors m))).sum =
      2*(m*p*q) + excess (sigma m) t u := by
    rw [sum_adjoin, sum_adjoin]
    exact total_identity hm hs hl hr (Nat.le_trans h.lower h.upper)
  have hσ := (hd.total hn).symm.trans htots
  have he₂ := h.excess_small hs hm
  have he₁ : excess (sigma m) t u < p*q := by
    rw [Nat.mul_comm p q]
    exact Nat.lt_trans he₂ (Nat.mul_lt_mul_of_pos_right (show m < q by omega) (by omega))
  have he₃ : excess (sigma m) t u < m*q :=
    Nat.lt_trans he₂ (Nat.mul_lt_mul_of_pos_left hpq hm0)
  refine ⟨?_, ?_, all_deficient hn hp hq hpmq hqmp hσ he₁ he₂ he₃⟩
  · rw [hσ]
    unfold excess
    omega
  · intro hrep
    have ho₁ := hp.odd (by omega)
    have ho₂ := hq.odd (by omega)
    have heven : (t-u) % 2 = 0 := by omega
    obtain ⟨_, hf⟩ := excess_subset hd htots hrep
    obtain ⟨a, b, c, ha, hr⟩ := split_subset hf he₁
    exact no_representation h hs heven ha hr

#print axioms all_deficient
#print axioms primitive_weird

/-! Specialization to powers of two and the conditional infinitude statement. -/

theorem prime_two : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have := Nat.pos_of_dvd_of_pos hd (by decide)
  have := Nat.le_of_dvd (by decide) hd
  omega

theorem divisor_two_step {k : Nat} (h : d ∣ 2^(k+1)) :
    d = 1 ∨ ∃ a, a ∣ 2^k ∧ 2*a = d := by
  induction k generalizing d with
  | zero =>
    rw [Nat.pow_one] at h
    rcases prime_two.2 d h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨1, Nat.one_dvd _, by omega⟩
  | succ k ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp h
    rcases prime_two.2 b hb with rfl | rfl
    · rw [Nat.mul_one]
      rcases ih ha with he | ⟨v, hv, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨v, Nat.dvd_trans hv (Nat.pow_dvd_pow 2 (Nat.le_succ k)), he⟩
    · exact Or.inr ⟨a, ha, Nat.mul_comm _ _⟩

theorem sigma_two_pow (k : Nat) : sigma (2^k) + 1 = 2 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hc := canonical (show 0 < 2^k from Nat.pow_pos (by decide))
    have hd : Enumerates (2^(k+1)) (1 :: (divisors (2^k)).map (2 * ·)) := by
      constructor
      · apply List.nodup_cons.mpr
        refine ⟨?_, nodup_scaled (by decide) hc.nodup⟩
        intro h
        obtain ⟨a, _, ha⟩ := List.mem_map.mp h
        omega
      · intro a
        simp only [List.mem_cons, List.mem_map, hc.mem]
        constructor
        · rintro (rfl | ⟨v, hv, rfl⟩)
          · exact Nat.one_dvd _
          · rw [Nat.pow_succ']
            exact Nat.mul_dvd_mul_left _ hv
        · exact divisor_two_step
    rw [← hd.total (Nat.pow_pos (by decide)), List.sum_cons, sum_scaled,
        Nat.pow_succ 2 k]
    unfold sigma at ih
    omega

def Occupied (m : Nat) : Prop :=
  ∃ X p q t u w j, 2*sigma m = X ∧ Prime p ∧ Prime q ∧ Window X p q t u w j

/-- This is a conditional implication. The premise is the remaining
prime-existence input for large powers of two. -/
theorem unbounded_of_windows
    (hw : ∃ k₀, ∀ k, k₀ ≤ k → Occupied (2^k)) :
    ∀ B, ∃ n, B < n ∧ IsPrimitiveWeird n := by
  obtain ⟨k₀, hw⟩ := hw
  intro B
  let k := k₀+B
  obtain ⟨X, p, q, t, u, w, j, hs, hp, hq, h⟩ := hw k (Nat.le_add_right _ _)
  have hk : B < 2^k := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self
  have h₁ := Nat.le_mul_of_pos_right (2^k) (show 0 < p from Nat.lt_trans (by decide) hp.1)
  have h₂ := Nat.le_mul_of_pos_right (2^k*p) (show 0 < q from Nat.lt_trans (by decide) hq.1)
  exact ⟨2^k*p*q, by omega, primitive_weird (sigma_two_pow k) hs hp hq h⟩

#print axioms unbounded_of_windows

/-! A concrete instance, verified using only kernel reduction and the
general theorem above. No enumeration up to the final number is needed. -/

/-- Check the trial divisors 2 through r+1 inclusive. -/
def trial (p : Nat) : Nat → Bool
 | 0 => true
 | r+1 => (decide (p % (r+2) ≠ 0)) && trial p r

theorem trial_lower (p : Nat) {r i : Nat} (ht : trial p r = true)
    (hi : i ∣ p) (h2 : 2 ≤ i) : r+2 ≤ i := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [trial, Bool.and_eq_true, decide_eq_true_eq] at ht
    have := ih ht.2
    have hn : i ≠ r+2 := by
      intro he
      rw [he] at hi
      exact ht.1 (Nat.mod_eq_zero_of_dvd hi)
    omega

theorem trial_prime (p r : Nat) (hp : 1 < p) (hr : p < (r+2)*(r+2))
    (ht : trial p r = true) : Prime p := by
  have lower : ∀ i, i ∣ p → i ≠ 1 → r+2 ≤ i := by
    intro i hi hn
    have h0 := Nat.pos_of_dvd_of_pos hi (show 0 < p by omega)
    exact trial_lower p ht hi (by omega)
  refine ⟨hp, ?_⟩
  intro d hd
  by_cases h : d = 1
  · exact Or.inl h
  have hl := lower d hd h
  obtain ⟨k, hk⟩ := hd
  by_cases h1 : k = 1
  · rw [h1, Nat.mul_one] at hk
    exact Or.inr hk.symm
  have hl' := lower k ⟨d, hk.trans (Nat.mul_comm _ _)⟩ h1
  have := Nat.mul_le_mul hl hl'
  omega

theorem from_two_pow (k : Nat) {X t u w j : Nat} (hx : X+2 = 4 * 2^k)
    (hp : Prime p) (hq : Prime q) (h : Window X p q t u w j) :
    IsPrimitiveWeird (2^k * p * q) := by
  have hm := sigma_two_pow k
  have hs : 2 * sigma (2^k) = X := by omega
  exact primitive_weird hm hs hp hq h

theorem sample : IsPrimitiveWeird (2^11 * 8147 * 8233) := by
  have hp := trial_prime 8147 89 (by decide) (by decide) (by decide +kernel)
  have hq := trial_prime 8233 89 (by decide) (by decide) (by decide +kernel)
  have h : Window 8190 8147 8233 43 43 43 0 := by constructor <;> decide
  exact from_two_pow 11 (by decide) hp hq h

#print axioms sample

/-- An asymmetric pair with u < w < t and phase bin j = 4. -/
theorem sample_shifted : IsPrimitiveWeird (2^20 * 4190083 * 4198517) := by
  have hp := trial_prime 4190083 2045 (by decide) (by decide) (by decide +kernel)
  have hq := trial_prime 4198517 2048 (by decide) (by decide) (by decide +kernel)
  have h : Window 4194302 4190083 4198517 4219 4215 4216 4 := by constructor <;> decide
  exact from_two_pow 20 (by decide) hp hq h

#print axioms sample_shifted

end PrimitiveWeird
