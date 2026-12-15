module

public import TraceCorrelations.Finite

/-! # The cost of both schedules is uniform in the input -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


theorem charge_limit (fast : Bool) (S : Finset ℕ) (H k : ℕ) :
    #(chargedSet fast S H k) ≤ #S + (4*H+1+2*(k+1)) := by
  cases fast
  · simp [chargedSet]
  · rw [chargedSet, ite_eq_left rfl, fixed]
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [card_range,opening,ite_eq_left rfl]
    have := (batch_limit H k).2
    omega

theorem power_absorb {r c : ℝ} (hr : r < 1) (hc : 0 < c) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, A * L^r ≤ L*c := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hr)).eventually (eventually_ge_atTop (A/c))]
    with L hL h
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h) (Real.rpow_pos_of_pos hL r).le
  refine he.trans_eq ?_
  rw [mul_right_comm, ← Real.rpow_add hL, sub_add_cancel, Real.rpow_one]

theorem powers_cost {g δ : ℝ} (hg : 0 ≤ g) (hgl : g < 1) (hd : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log T)^g →
      (2:ℝ)^(9*H+2) ≤ (T:ℝ)^δ := by
  have hlog : Tendsto (fun T:ℕ => log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (power_absorb hgl hd 11),
    hlog.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with T ht hL hp H h
  have ht' : 11*(log T)^g ≤ log T*δ := ht
  have hw := Real.one_le_rpow (show 1≤log T from hL) hg
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,Real.log_rpow (by positivity)]
  push_cast
  have hu := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ 9*(H:ℝ)+2 by positivity)
  linarith

theorem fourth_cost {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, (10*log T)^4 ≤ (T:ℝ)^δ := by
  filter_upwards [log_power_small (show 0<δ/4 by positivity) 10, eventually_ge_atTop 1]
    with T h ht
  have hw : 0 ≤ log T := log_nonneg (by exact_mod_cast ht)
  have e := pow_le_pow_left₀ (by positivity) h 4
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    show δ/4*4=δ by ring] at e
  exact e

theorem paid_power {g t : ℝ} (hg : 0 ≤ g) (hgl : g < 1) (ht : 0<t) (S : Finset ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ k : ℕ, T = 2^k → ∀ H : ℕ, (H:ℝ) ≤ (log T)^g →
      ∀ fast : Bool, (mult H T (chargedSet fast S H k):ℝ) ≤ (T:ℝ)^(2*g+t) := by
  let r := g+t/4
  have hr : 0<r := by unfold r; positivity
  have hlog : Tendsto (fun T:ℕ => log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [power_windows hr.le (half_pos ht),
    ((tendsto_rpow_atTop hr).comp hlog).eventually (eventually_ge_atTop 26),
    hlog.eventually (eventually_ge_atTop (max 1 (#S:ℝ))),eventually_gt_atTop 0]
    with T hp hv hL hT k hk H hu fast
  change 26 ≤ (log T)^r at hv
  change max 1 (#S:ℝ) ≤ log T at hL
  obtain ⟨h1,h2⟩ := max_le_iff.mp hL
  have hu' : (H:ℝ) ≤ log T :=
    hu.trans (Real.rpow_le_self_of_one_le h1 hgl.le)
  have hx := count_levels hT (show T ≤ 4*T by omega) h1
  rw [show Nat.log 2 T = k by rw [hk,Nat.log_pow (by decide)]] at hx
  rw [show 2*g+t = 2*r+t/2 by unfold r; ring]
  refine hp H (hu.trans (rpow_le_rpow_of_exponent_le h1 (by unfold r; linarith))) _ ?_
  have hq := Nat.cast_le (α:=ℝ) |>.mpr (charge_limit fast S H k)
  push_cast at hq
  linarith [mul_le_mul_of_nonneg_right hv (show 0≤log T by linarith)]

end
end TraceCorrelations
end
