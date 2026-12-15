module

public import TraceCorrelations.Masks

/-! # One observation per dyadic shell in a fixed square class -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


/-- Consecutive squares leave a gap of at least 2A−1 on either side of A². -/
theorem square_gap {A z : ℤ} (hz : 0 ≤ z) (e : z ≠ A) :
    z^2 ≤ A^2-(2*A-1) ∨ A^2+(2*A+1) ≤ z^2 := by
  rcases lt_or_gt_of_ne e with a | a
  · left
    nlinarith [show z+1 ≤ A by omega]
  · by_cases h : 0 ≤ A
    · right
      nlinarith [show A+1 ≤ z by omega]
    · by_cases u : 1-A < z
      · right
        nlinarith
      · left
        nlinarith

/-- Elementary replacement for the degree-two input. The two endpoints cannot
both occur even in a closed shell. -/
theorem dyadic_gap {x y d z : ℤ} (hd : d ∈ D) (hx : 2 ≤ x) (hy : x < y)
    (hz : 0 ≤ z) (e : z^2 = (x^2-d)*(y^2-d)) : 2*x < y := by
  by_contra! hh
  obtain ⟨hl,hu,hn⟩ := d_bounds hd
  have h : 2*(y-x)^2 ≤ x*y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*y-x by omega)]
  have hc : 6 ≤ x*y := by nlinarith
  have he : (x*y-d)^2-z^2=d*(y-x)^2 := by rw [e]; ring
  have ne : z ≠ x*y-d := by
    intro heq
    have : 0 < (y-x)^2 := by have := sub_pos.mpr hy; positivity
    rw [heq, sub_self] at he
    exact mul_ne_zero hn this.ne' he.symm
  rcases square_gap hz ne with u | u
  · nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (y-x))]
  · nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (y-x))]

theorem point_le {H T n : ℕ} {i : Label} (hi : i ∈ window H) (hn : n ∈ range T) :
    point i n ≤ T+H := by
  have := (win.mp hi).1
  unfold point
  rw [mem_range] at hn
  omega

theorem obs_le {H T n : ℕ} {i : Label} (hi : i ∈ window H) (hn : n ∈ range T) :
    obs n i ≤ (T+H+2)^2 := by
  have ha : (point i n : ℤ) ≤ T+(H:ℤ) := by exact_mod_cast point_le hi hn
  have hd := (win.mp hi).2
  zify
  rw [(obs_ok hd n).2]
  nlinarith [(d_bounds hd).1]

theorem shell_gap {n m : ℕ} {i : Label} (hd : i.2 ∈ D) (h : n < m)
    (e : mask (obs n i) = mask (obs m i)) :
    Nat.log 2 (point i n) < Nat.log 2 (point i m) := by
  obtain ⟨hn,a⟩ := obs_ok hd n
  obtain ⟨hm,b⟩ := obs_ok hd m
  obtain ⟨z,hz⟩ := mask_pair hn hm e
  zify at hz
  rw [a,b] at hz
  have hx : 2 * point i n < point i m := by
    exact_mod_cast dyadic_gap hd (by unfold point; omega) (by unfold point; omega)
      (Int.natCast_nonneg z) hz
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_succ']
  exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by unfold point; omega))).trans hx.le

/-- The prime mask and one dyadic index recover the origin. -/
theorem shell_injective {i : Label} (hd : i.2 ∈ D) :
    Function.Injective (fun n => (mask (obs n i), Nat.log 2 (point i n))) := by
  intro n m e
  obtain ⟨he,hl⟩ := Prod.mk.inj e
  rcases lt_trichotomy n m with h|h|h
  · exact ((shell_gap hd h he).ne hl).elim
  · exact h
  · exact ((shell_gap hd h he.symm).ne hl.symm).elim

end
end TraceCorrelations
end
