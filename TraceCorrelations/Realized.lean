module

public import TraceCorrelations.Choice

/-! # Charging one test in the eventual sign sequence -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem charged {s H k r : ℕ} {fast : Bool} (hw : fits s H k) (hr : opening fast s < r)
    (S : Finset ℕ) (h a : ℕ → ℝ) :
    energy (fixed S r) h a H k / divisor fast S s H k ≤ cost fast S h a r := by
  have hb : s ∈ range r := mem_range.mpr ((opening_ge _ _).trans_lt hr)
  refine le_trans ?_ (single_le_sum (f:=fun j => fee fast S h a j r)
    (fun _ _ => fee_pos _ _ _ _ _ _) hb)
  rw [fee,ite_eq_left hr]
  obtain ⟨u,v,w⟩ := hw
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  unfold bill
  have pos (j l : ℕ) : 0 ≤ energy (fixed S r) h a (j+1) l / divisor fast S s (j+1) l :=
    div_nonneg (energy_pos _ _ _ _ _) (divisor_pos _ _ _ (by omega) _).le
  exact le_trans (single_le_sum (fun l _ => pos i l) (mem_range.mpr w))
    (single_le_sum (fun j _ => sum_nonneg fun l _ => pos j l)
      (mem_range.mpr (show i < 4^s by omega)))

theorem realized {s H k : ℕ} (hw : fits s H k) (fast : Bool) (S : Finset ℕ)
    {ξ : ℕ → ℝ} (hξ : Binary ξ) (h : ℕ → ℝ) :
    actual h (chosen fast S ξ h) H k ≤ divisor fast S s H k := by
  let r := (2^k+H+2)^2 + opening fast s + 1
  have e := charged hw (show opening fast s < r by unfold r; omega) S h (table fast S ξ h r)
  have hu := e.trans ((no_drift fast S hξ h r).trans (reserves r))
  rw [settled h S (show (2^k+H+2)^2 < r by unfold r; omega)
    (fun _ hp => frozen fast S ξ h hp),div_le_one (divisor_pos fast S s hw.1 k)] at hu
  exact hu

theorem batch_covers {H : ℕ} (hH : 0<H) (k : ℕ) : fits (batch H k) H k := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1<4) (2*k+1)
  rw [pow_succ] at ht
  have hc : Nat.log 4 (2*k+1) ≤ batch H k := le_sup_right
  have hv : Nat.clog 4 H ≤ batch H k := le_sup_left
  exact ⟨hH,(Nat.clog_le_iff_le_pow (by decide)).mp hv,
    by have := Nat.pow_le_pow_right (by decide : 0<4) hc; omega⟩

theorem horizon_batch (H : ℕ) : 2 * Nat.clog 4 H ≤ H ∧ 4^(Nat.clog 4 H) ≤ 4*H+1 := by
  by_cases hh : 1<H
  · have u := Nat.pow_pred_clog_lt_self 4 hh
    have hc := Nat.clog_pos (by decide : 1<4) hh
    have v (s : ℕ) : 2*s+1 ≤ 4^s := by
      induction s with
      | zero => norm_num
      | succ j ih => rw [pow_succ]; omega
    have h := v (Nat.clog 4 H).pred
    have es : (Nat.clog 4 H).pred + 1 = Nat.clog 4 H := Nat.succ_pred_eq_of_pos hc
    have e : 4^Nat.clog 4 H = 4^(Nat.clog 4 H).pred * 4 := by
      rw [← pow_succ,es]
    omega
  · have h := Nat.clog_le_of_le_pow (show H ≤ (4:ℕ)^0 by simpa using (le_of_not_gt hh))
    rw [show Nat.clog 4 H = 0 by omega]
    simp

theorem batch_limit (H k : ℕ) :
    4^(batch H k) ≤ max (2^H) (2*(k+1)) ∧ 4^(batch H k) ≤ max (4*H+1) (2*(k+1)) := by
  unfold batch
  rcases max_choice (Nat.clog 4 H) (Nat.log 4 (2*k+1)) with h|h
  · rw [h]
    refine ⟨?_,le_max_of_le_left (horizon_batch H).2⟩
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact le_max_of_le_left (Nat.pow_le_pow_right (by decide) (horizon_batch H).1)
  · rw [h]
    have ht := Nat.pow_log_le_self 4 (show 2*k+1≠0 by omega)
    constructor <;> omega

/-- A uniform geometric allowance for the original multiplicity. -/
theorem batch_square {H : ℕ} (hH : 0<H) (k : ℕ) :
    (16:ℝ)^(batch H k) ≤ 2^(2*H)*(k+1:ℝ)^2 := by
  have hx : 2 ≤ 2^H := Nat.le_self_pow hH.ne' _
  have h : 4^(batch H k) ≤ 2^H*(k+1) := by
    refine (batch_limit H k).1.trans (max_le ?_ (Nat.mul_le_mul_right _ hx))
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [show (16:ℝ)=4^2 by norm_num, ← pow_mul, mul_comm 2 (batch H k),pow_mul,
    mul_comm 2 H,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _

end
end TraceCorrelations
end
