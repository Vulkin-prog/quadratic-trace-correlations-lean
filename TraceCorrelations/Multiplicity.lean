module

public import TraceCorrelations.LogCosts

/-! # Power-log windows, moving prescriptions and the subpower corollary -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


/-- Uniform power-log extension of Lemma 6.1. Neither prime set nor horizon
is required to be chosen before the observation scale. -/
theorem power_windows {g ε : ℝ} (hg : 0 ≤ g) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log T)^g →
      ∀ S : Finset ℕ, (#S:ℝ) ≤ (log T)^g*log T →
        (mult H T S:ℝ) ≤ (T:ℝ)^(2*g+ε) := by
  let s := g+ε/8
  let c := ε/8
  have hc : 0 < c := by unfold c; positivity
  have hs : g < s := by unfold s; linarith
  have hlog : Tendsto (fun T:ℕ => log T) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), polylog_sublinear g hg,
    hlog.eventually (budget_eventual hc hs), hlog.eventually (eventually_ge_atTop 1),
    log_power_small (show 0<ε/2 by positivity) (4^(2*s)*exp 1*10)]
    with T ht hsub hbudget hL hsmall H hu S hS
  change 1 ≤ log T at hL
  have hp : 0 < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hl : 0 < log T := by linarith
  have hH := Nat.cast_le (α:=ℝ) |>.mp (hu.trans hsub)
  have hA : (#S:ℝ)+180*H*log T ≤ (c*log T)*(c*log T)^s := by
    refine le_trans ?_ hbudget
    change _ ≤ 181 * (log T)^g * log T
    linarith [mul_le_mul_of_nonneg_right hu hl.le]
  refine (mult_envelope (hg.trans hs.le) (by positivity) ht hH hL hA).trans ?_
  calc
    _ = ((T:ℝ)^(2*s)*T^(2*c)) * (4^(2*s)*exp 1*10*log T) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hp (2*c), show 2*(c*log T)=log T*(2*c) by ring]
      ring
    _ ≤ ((T:ℝ)^(2*s)*T^(2*c))*T^(ε/2) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by
      rw [← rpow_add hp, ← rpow_add hp, show 2*s+2*c+ε/2 = 2*g+ε by unfold s c; ring]

theorem mult_bounds {T H : ℕ} (S : Finset ℕ) (hT : 0<T) (hH : 0<H) :
    1 ≤ mult H T S ∧ mult H T S ≤ T := by
  have hj : ({(0,2)} : Finset Label) ∈ (window H).powerset.erase ∅ := by
    simp [window,D,hH]
  have hn : 0 ∈ range T := mem_range.mpr hT
  constructor
  · have hb : 1 ≤ #(fibre T S {(0,2)} (cls S (value {(0,2)} 0))) := card_pos.mpr ⟨0, mem_filter.mpr ⟨hn,rfl⟩⟩
    exact le_trans (le_trans hb
      (Finset.le_sup (f:=fun n => #(fibre T S {(0,2)} (cls S (value {(0,2)} n)))) hn))
      (Finset.le_sup (f:=fun J => (range T).sup fun n => #(fibre T S J (cls S (value J n)))) hj)
  · unfold mult
    simp only [Finset.sup_le_iff]
    intro J _ n _
    exact (card_le_card (filter_subset _ _)).trans (card_range _).le

/-- The conclusion of Lemma 6.1 for all subpower functions of log T,
including fixed windows and arbitrary powers of log log T. -/
theorem subpower_windows (H : ℕ → ℕ) (S : Finset ℕ)
    (hH : ∀ r : ℝ, 0 < r → ∀ᶠ T : ℕ in atTop, (H T:ℝ) ≤ (log T)^r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (mult (H T) T S:ℝ) ≤ (T:ℝ)^ε := by
  have hr : 0 < ε/4 := by positivity
  filter_upwards [power_windows hr.le (half_pos he), hH _ hr,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 1 (#S:ℝ)))] with T h hu hL
  change max 1 (#S:ℝ) ≤ log T at hL
  obtain ⟨a,b⟩ := max_le_iff.mp hL
  have hh : (#S:ℝ) ≤ (log T)^(ε/4)*log T :=
    b.trans (le_mul_of_one_le_left (by linarith) (Real.one_le_rpow a hr.le))
  simpa only [show 2*(ε/4)+ε/2 = ε by ring] using h _ hu S hh

theorem fixed_windows (H : ℕ) (S : Finset ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (mult H T S:ℝ) ≤ (T:ℝ)^ε := by
  refine subpower_windows (fun _ => H) S (fun r hr => ?_) he
  exact ((tendsto_rpow_atTop hr).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (H:ℝ))

theorem moving_windows (H : ℕ → ℕ) (S : Finset ℕ)
    (hH : (fun T => (H T:ℝ)) =o[atTop] (fun T => log (log T)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (mult (H T) T S:ℝ) ≤ (T:ℝ)^ε := by
  refine subpower_windows H S (fun r hr => ?_) he
  filter_upwards [hH.bound zero_lt_one,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      ((isLittleO_log_rpow_atTop hr).bound zero_lt_one),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)]
    with T h u k
  change 0 < log T at k
  rw [one_mul] at h
  have hw := h.trans u
  simpa only [Function.comp_apply, Real.norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (H T)),
    abs_of_nonneg (Real.rpow_pos_of_pos k r).le] using hw

end
end TraceCorrelations
end
