module

public import TraceCorrelations.Choice

/-! # A uniform finite use bound on prime queries -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem source_one {h : ℕ → ℝ} (hh : Source h) : h 1 = 1 := by
  simpa using (hh.2 1 1 (by decide) (by decide)).trans (unit_sq (hh.1 1 (by decide)))

theorem agree_all {h h' : ℕ → ℝ} {B : ℕ} (hh : Source h) (hg : Source h') (e : agree B h h')
    (n : ℕ) (hn : 0<n) (hb : n ≤ B) : h n = h' n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => rw [source_one hh,source_one hg]
  | prime p hp => exact e p hb hp
  | mul a b ha h'₁ =>
    obtain ⟨v,u⟩ := Nat.pos_of_mul_pos_left hn, Nat.pos_of_mul_pos_right hn
    rw [hh.2 _ _ u v,hg.2 _ _ u v, ha u ((Nat.le_mul_of_pos_right _ v).trans hb),
      h'₁ v ((Nat.le_mul_of_pos_left _ u).trans hb)]

theorem active_reach {fast : Bool} {p s : ℕ} (he : opening fast s ≤ p) : 4^s ≤ reach fast p := by
  cases fast
  · exact Nat.pow_le_pow_right (by decide) he
  · have ht : 4^s ≤ p+1 := by simp [opening] at he; omega
    exact Nat.pow_le_pow_right (by decide) (Nat.le_log_of_pow_le (by decide) ht)

theorem faster (p : ℕ) : reach true p ≤ p+1 :=
  Nat.pow_log_le_self _ (by omega)

theorem active_obs {fast : Bool} {p s k H n : ℕ} {i : Label} (he : opening fast s ≤ p)
    (hH : H ≤ 4^s) (hk : k < 2*4^s) (hn : n < 2^k) (hi : i ∈ window H) :
    obs n i ≤ query fast p := by
  have h0 := active_reach he
  have hp := point_le hi (mem_range.mpr hn)
  have hc : point i n ≤ 2^(2*reach fast p-1)+reach fast p :=
    hp.trans (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega)) (by omega))
  have hd := (win.mp hi).2
  refine le_max_of_le_right ?_
  have hw := Nat.pow_le_pow_left hc 2
  zify at hw ⊢
  rw [(obs_ok hd n).2]
  linarith [(d_bounds hd).1]

theorem bill_congr {fast : Bool} {p s : ℕ} {h h' : ℕ → ℝ}
    (hh : Source h) (hg : Source h') (e : agree (query fast p) h h')
    (he : opening fast s ≤ p) (S : Finset ℕ) (a : ℕ → ℝ) (r : ℕ) :
    bill fast S h a s r = bill fast S h' a s r := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
  have hw (n : ℕ) (hn : n<2^k) : word (i+1) h n = word (i+1) h' n := by
    apply filter_congr
    intro l hl
    rw [agree_all hh hg e _ (obs_ok (win.mp hl).2 n).1
      (active_obs he (mem_range.mp hi) (mem_range.mp hk) hn hl)]
  refine congrArg (· / divisor fast S s (i+1) k) ?_
  refine sum_congr rfl fun J _ => tree_congr (T:=2^k) ?_ (by simp)
  intro n hn m hm
  simp only [gram,blocks,hw n hn,hw m hm]
  split_ifs <;> rfl

theorem cost_congr {fast : Bool} {p r : ℕ} {h h' : ℕ → ℝ}
    (hh : Source h) (hg : Source h') (e : agree (query fast p) h h') (hr : r ≤ p)
    (S : Finset ℕ) (a : ℕ → ℝ) :
    cost fast S h a (r+1) = cost fast S h' a (r+1) := by
  refine sum_congr rfl fun s _ => ?_
  unfold fee
  split_ifs with ht
  · exact bill_congr hh hg e (by omega) _ _ _
  · rfl

theorem table_congr {fast : Bool} {p r : ℕ} {h h' : ℕ → ℝ}
    (hh : Source h) (hg : Source h') (e : agree (query fast p) h h') (hr : r ≤ p+1)
    (S : Finset ℕ) (ξ : ℕ → ℝ) :
    table fast S ξ h r = table fast S ξ h' r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [table_succ,table_succ,ih (by omega)]
    simp only [decideNext,cost_congr hh hg e (show r ≤ p by omega)]

/-- A common prime-sign modulus for the two output factors, independent of
the input values and of the number of primes prescribed. -/
theorem finite_use {fast : Bool} {p : ℕ} {h h' : ℕ → ℝ}
    (hh : Source h) (hg : Source h') (e : agree (query fast p) h h') (S : Finset ℕ)
    (ξ : ℕ → ℝ) :
    agree p (F fast S ξ h) (F fast S ξ h') ∧ agree p (G fast S ξ h) (G fast S ξ h') := by
  have hf : agree p (F fast S ξ h) (F fast S ξ h') := by
    intro q hq hp
    rw [F,F,sign_prime _ hp,sign_prime _ hp,chosen,chosen,table_congr hh hg e
      (show q+1 ≤ p+1 by omega)]
  refine ⟨hf,fun q hq hp => ?_⟩
  rw [G,G,hf q hq hp,e q (hq.trans (le_max_left _ _)) hp]

end
end TraceCorrelations
end
