module

public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Linarith
public import Weird470.Residue

/-!
# A reduction of Erdős problem 470 to a local assertion about primes

This file uses the primitive predicate in the statement of Erdős 470
and the definitions of weirdness and divisors from Mathlib. It does
not import a file containing an open theorem. This module isolates a premise on primes.
The theorem Erdos470.Elementary.local_prime_theorem in Elementary470.lean
proves that premise and supplies it to the reduction below.
-/

@[expose] public section

namespace Erdos470

/-- The predicate in the Formal Conjectures statement of part (ii). -/
def PrimitiveWeird (n : ℕ) := n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird

end Erdos470

namespace PrimitiveWeird

theorem sigma_mathlib {n : ℕ} (hn : 0 < n) :
    sigma n = (∑ d ∈ n.divisors, d) := by
  have h : Enumerates n n.divisors.toList := by
    refine ⟨Finset.nodup_toList _, ?_⟩
    intro d
    rw [Finset.mem_toList, Nat.mem_divisors, and_iff_left hn.ne']
  exact (h.total hn).symm.trans (Finset.sum_toList _)

theorem IsPrimitiveWeird.mathlib {n : ℕ} (h : IsPrimitiveWeird n) :
    Erdos470.PrimitiveWeird n := by
  obtain ⟨ha, hnp, hd⟩ := h
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    have h₀ : sigma 0 = 0 := by decide
    omega)
  rw [sigma_mathlib hn, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ha
  refine ⟨⟨by unfold Nat.Abundant; omega, ?_⟩, ?_⟩
  · rintro ⟨_, s, hs, hsum⟩
    exact hnp ⟨s.toList, s.nodup_toList, fun d hmem =>
      Nat.mem_properDivisors.mp (hs (Finset.mem_toList.mp hmem)), s.sum_toList.trans hsum⟩
  · intro d hdv hw
    have hm := Nat.mem_properDivisors.mp hdv
    have hc := hd d hm.1 hm.2
    rw [sigma_mathlib (Nat.pos_of_mem_properDivisors hdv),
        Nat.sum_divisors_eq_sum_properDivisors_add_self] at hc
    have ha' := hw.1
    unfold Nat.Abundant at ha'
    omega

end PrimitiveWeird

namespace Erdos470

/-- A prime occurs in the interval [y-A,y]. -/
def NearPrime (A y : ℕ) : Prop := ∃ p, Nat.Prime p ∧ p ≤ y ∧ y ≤ p+A

/-- Local prime estimate used by the reduction. For some admissible H,
the window width A is the integer part of X / (1000 H).
The set B contains the exceptional centers. -/
def LocalPrimes : Prop :=
  ∃ X₀, ∀ X : ℕ, X₀ ≤ X → ∃ H A : ℕ, ∃ B : Finset ℕ,
    0 < H ∧ 10000*H ≤ X ∧ X ≤ H*H ∧ 2700*(H*H*H) ≤ X*X ∧
    1000*H*A ≤ X ∧ X < 1000*H*(A+1) ∧ 5000*B.card ≤ H ∧
    ∀ y, X ≤ y+2*H → y ≤ X+2*H → y ∉ B → NearPrime A y

section Phase

variable {X H A K j : ℕ}

/-- A phase interval contains every integer in a short consecutive run.
No estimates on the distribution of fractional parts are needed. -/
theorem run_of_phase (hh : 0 < H) (hx : 10000*H ≤ X)
    (ha : 1000*H*A ≤ X) (hb : X ≤ H*H)
    (h₁ : H*H ≤ j*X) (h₂ : j*X ≤ 2*(H*H)) :
    ∃ b : ℕ, ∀ i : ℕ, i ≤ A →
      H < b+i ∧ b+i ≤ 2*H ∧
      5*(j*X)+X < 5*((b+i)*(b+i)) ∧ 4*((b+i)*(b+i)) < 4*(j*X)+X := by
  have hxpos : 0 < X := by omega
  have hA : A ≤ H := by
    apply Nat.le_of_mul_le_mul_left _ hh
    linarith
  have hp : 5*(j*X)+X < 5*((2*H)*(2*H)) := by linarith
  have hex : ∃ b : ℕ, 5*(j*X)+X < 5*(b*b) := ⟨2*H, hp⟩
  let b := Nat.find hex
  have hb₀ : 5*(j*X)+X < 5*(b*b) := Nat.find_spec hex
  have hb₁ : H < b := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h
    omega
  have hb₂ : b ≤ 2*H := Nat.find_min' hex hp
  obtain ⟨a, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have hprev : 5*(a*a) ≤ 5*(j*X)+X :=
    Nat.le_of_not_gt (Nat.find_min hex (show a < b by omega))
  refine ⟨b, ?_⟩
  intro i hi
  have hmi := Nat.mul_self_le_mul_self (Nat.le_add_right b i)
  have hgap := Nat.mul_le_mul (show i+1 ≤ A+1 by omega) (show b+i+a ≤ 5*H by omega)
  have h₃ : 4*((b+i)*(b+i)) < 4*(j*X)+X := by
    rw [ht] at hgap ⊢
    linarith
  have h₄ : b+i ≤ 2*H := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h.le
    linarith
  exact ⟨by omega, h₄, by omega, h₃⟩


/-- Different bins of the square phase cannot give the same integer. -/
theorem unique_bin {w j' : ℕ}
    (lo : 5*(j*X)+X < 5*(w*w)) (hi : 4*(w*w) < 4*(j*X)+X)
    (lo' : 5*(j'*X)+X < 5*(w*w)) (hi' : 4*(w*w) < 4*(j'*X)+X) :
    j = j' := by
  rcases lt_trichotomy j j' with h|h|h
  · have := Nat.mul_le_mul_right X (show j+1 ≤ j' by omega)
    linarith
  · exact h
  · have := Nat.mul_le_mul_right X (show j'+1 ≤ j by omega)
    linarith

/-- The number of eligible distances exceeds the number of forbidden
distances. We allow an arbitrary finite set of exceptions. -/
theorem avoid_exceptions (hh : 0 < H) (hx : 10000*H ≤ X)
    (hb : X ≤ H*H) (ha : 1000*H*A ≤ X) (ha' : X < 1000*H*(A+1))
    (D : Finset ℕ) (hs : 2500*D.card ≤ H) :
    ∃ w j : ℕ, w ∉ D ∧ H < w ∧ w ≤ 2*H ∧
      5*(j*X)+X < 5*(w*w) ∧ 4*(w*w) < 4*(j*X)+X := by
  have hx' : 0 < X := by omega
  let K := H*H/X
  have hk : K*X ≤ H*H := Nat.div_mul_le_self _ _
  have hk' : H*H < X*(K+1) := Nat.lt_mul_div_succ _ hx'
  have hp : 0 < K := Nat.div_pos hb hx'
  have hsize : H < 2000*(K*(A+1)) := by
    have hi := Nat.mul_lt_mul_of_pos_left ha' hp
    have := Nat.le_mul_of_pos_left X hp
    apply Nat.lt_of_mul_lt_mul_left (a := H)
    linarith
  let bin (i : ℕ) := K+1+i
  have hr (i : ℕ) : ∃ b : ℕ, i < K → ∀ r : ℕ, r ≤ A →
      H < b+r ∧ b+r ≤ 2*H ∧
      5*(bin i*X)+X < 5*((b+r)*(b+r)) ∧ 4*((b+r)*(b+r)) < 4*(bin i*X)+X := by
    by_cases hi : i < K
    · have h₁ : H*H ≤ bin i*X := by
        have := Nat.mul_le_mul_right X (show K+1 ≤ bin i by unfold bin; omega)
        linarith
      have h₂ : bin i*X ≤ 2*(H*H) := by
        have := Nat.mul_le_mul_right X (show bin i ≤ 2*K by unfold bin; omega)
        linarith
      obtain ⟨b, hc⟩ := run_of_phase hh hx ha hb h₁ h₂
      exact ⟨b, fun _ => hc⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  let b (i : ℕ) := Classical.choose (hr i)
  let f (ir : ℕ × ℕ) := b ir.1 + ir.2
  let S := (Finset.range K) ×ˢ (Finset.range (A+1))
  have valid (x : ℕ × ℕ) (hxS : x ∈ S) :
      H < f x ∧ f x ≤ 2*H ∧
      5*(bin x.1*X)+X < 5*(f x*f x) ∧ 4*(f x*f x) < 4*(bin x.1*X)+X := by
    have h := Finset.mem_product.mp hxS
    exact (Classical.choose_spec (hr x.1)) (Finset.mem_range.mp h.1)
      x.2 (Nat.le_of_lt_succ (Finset.mem_range.mp h.2))
  by_contra! hno
  have hf : Set.MapsTo f ↑S ↑D := by
    intro x hxs
    obtain ⟨a₁, a₂, a₃, a₄⟩ := valid x hxs
    by_contra hb'
    exact hno (f x) (bin x.1) hb' a₁ a₂ a₃ |>.not_gt a₄
  have hinj : Set.InjOn f ↑S := by
    rintro ⟨i,r⟩ h₁ ⟨i',r'⟩ h₂ he
    obtain ⟨_, _, h₃, h₄⟩ := valid _ h₁
    obtain ⟨_, _, h₅, h₆⟩ := valid _ h₂
    rw [he] at h₃ h₄
    have hid := unique_bin h₃ h₄ h₅ h₆
    change K+1+i = K+1+i' at hid
    have hi : i = i' := by omega
    subst i'
    change b i + r = b i + r' at he
    exact Prod.ext rfl (Nat.add_left_cancel he)
  have hc := Finset.card_le_card_of_injOn f hf hinj
  unfold S at hc
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hc
  omega

end Phase


/-- The local prime premise supplies both primes and the phase, for every
sufficiently large center X. -/
theorem LocalPrimes.windows (h : LocalPrimes) :
    ∃ X₀, ∀ X : ℕ, X₀ ≤ X → ∃ p q t u w j,
      Nat.Prime p ∧ Nat.Prime q ∧ 2 < p ∧ 2 < q ∧
      _root_.PrimitiveWeird.Window X p q t u w j := by
  obtain ⟨X₀, h⟩ := h
  refine ⟨X₀, ?_⟩
  intro X hX
  obtain ⟨H, A, B, hh, hx, hb, hc, ha, ha', he, hp⟩ := h X hX
  let Dl := B.image (fun y => X-y)
  let Dr := B.image (fun y => y-X)
  have hsize : 2500*(Dl ∪ Dr).card ≤ H := by
    have hl : Dl.card ≤ B.card := Finset.card_image_le
    have hr : Dr.card ≤ B.card := Finset.card_image_le
    have := Finset.card_union_le Dl Dr
    omega
  obtain ⟨w, j, hw, hw₁, hw₂, hw₃, hw₄⟩ := avoid_exceptions hh hx hb ha ha' _ hsize
  have hL : X-w ∉ B := by
    intro h'
    apply hw
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨X-w, h', by omega⟩)
  have hR : X+w ∉ B := by
    intro h'
    apply hw
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨X+w, h', by omega⟩)
  obtain ⟨p, hpp, hpl, hpr⟩ := hp _ (by omega) (by omega) hL
  obtain ⟨q, hqq, hql, hqr⟩ := hp _ (by omega) (by omega) hR
  let t := X-p
  let u := q-X
  have hA : A ≤ H := by
    apply Nat.le_of_mul_le_mul_left _ hh
    linarith
  have h₁ : t ≤ 3*H := by unfold t; omega
  have h₂ : t-u ≤ 2*A := by unfold t u; omega
  have h₃ : 100*((t-u)*t) ≤ X := by
    have := Nat.mul_le_mul h₂ h₁
    linarith
  have h₄ : 100*(t*t*t) ≤ X*X := by
    have := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₁) h₁
    linarith
  refine ⟨p, q, t, u, w, j, hpp, hqq, by omega, by omega,
    ⟨by omega, ?_, ?_, ?_, ?_, by omega, h₃, h₄, hw₃, hw₄⟩⟩
  all_goals
    simp only [t, u]
    omega


/-- Every sufficiently large almost-perfect base works. -/
theorem many_bases (h : LocalPrimes) :
    ∃ M, ∀ m : ℕ, M ≤ m → (∑ d ∈ m.divisors, d)+1 = 2*m →
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ 2 < p ∧ 2 < q ∧
      PrimitiveWeird (m*p*q) := by
  obtain ⟨X₀, hw⟩ := h.windows
  refine ⟨X₀+1, ?_⟩
  intro m hm hs
  rw [← _root_.PrimitiveWeird.sigma_mathlib (show 0 < m by omega)] at hs
  obtain ⟨p,q,t,u,w,j,hp,hq,hp',hq',hwin⟩ :=
    hw (2 * _root_.PrimitiveWeird.sigma m) (by omega)
  exact ⟨p,q,hp,hq,hp',hq',(_root_.PrimitiveWeird.primitive_weird hs rfl
    (Nat.prime_def.mp hp) (Nat.prime_def.mp hq) hwin).mathlib⟩

/-- Conditional reduction to the exact predicate and conclusion of part (ii).
Elementary470.lean supplies the local assertion to derive unconditional infinitude. -/
theorem infinite_of_localPrimes (h : LocalPrimes) : Set.Infinite PrimitiveWeird := by
  obtain ⟨M,hM⟩ := many_bases h
  apply Set.infinite_of_forall_exists_gt
  intro B
  let k := M+B
  have hr : k < 2^k := Nat.lt_two_pow_self
  have hp : 0 < 2^k := by omega
  have hm := _root_.PrimitiveWeird.sigma_two_pow k
  rw [_root_.PrimitiveWeird.sigma_mathlib hp] at hm
  obtain ⟨p,q,_,_,hp',hq',hw⟩ := hM (2^k) (by unfold k at *; omega) hm
  have h₁ := Nat.le_mul_of_pos_right (2^k) (show 0 < p by omega)
  have h₂ := Nat.le_mul_of_pos_right (2^k*p) (show 0 < q by omega)
  exact ⟨2^k*p*q, hw, by unfold k at *; omega⟩

/-- The analogous reduction for part (i) would also need an odd base. -/
theorem odd_of_localPrimes (h : LocalPrimes)
    (hb : ∀ M, ∃ m : ℕ, M ≤ m ∧ Odd m ∧ (∑ d ∈ m.divisors, d)+1 = 2*m) :
    ∃ n : ℕ, n.Weird ∧ Odd n := by
  obtain ⟨M,hM⟩ := many_bases h
  obtain ⟨m,hm,ho,hs⟩ := hb M
  obtain ⟨p,q,hp,hq,hp',hq',hw⟩ := hM m hm hs
  exact ⟨m*p*q, hw.1, (ho.mul (hp.odd_of_ne_two (by omega))).mul (hq.odd_of_ne_two (by omega))⟩

/-- These examples are unconditional in Mathlib's definitions. -/
theorem small_instance : PrimitiveWeird (2^11 * 8147 * 8233) :=
  _root_.PrimitiveWeird.sample.mathlib

theorem shifted_instance : PrimitiveWeird (2^20 * 4190083 * 4198517) :=
  _root_.PrimitiveWeird.sample_shifted.mathlib


end Erdos470
