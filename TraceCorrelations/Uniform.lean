module

public import TraceCorrelations.Rates

/-! # Uniform coupling for all subpower horizons and beyond -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


theorem dyadic_estimate {g t : ℝ} (hg : 0 ≤ g) (ht : 0<t) (hu : g+t < 1/2) (S : Finset ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ k : ℕ, T=2^k → ∀ H : ℕ, 0<H → (H:ℝ) ≤ (log T)^g →
      ∀ N : ℕ, 0<N → N ≤ T → T ≤ 2*N →
      ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
        (errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤ (T:ℝ)^(2*g+2*t-1) := by
  have hgl : g<1 := by linarith
  filter_upwards [powers_cost hg hgl (half_pos ht), fourth_cost (half_pos ht),
    paid_power hg hgl ht S,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with T e f m l p k hk H hh hw N hn b c fast ξ h hξ hs
  have hc := count_levels p (show T ≤ 4*T by omega) l
  rw [show Nat.log 2 T = k by rw [hk,Nat.log_pow (by decide)]] at hc
  have ha := (pow_le_pow_left₀ (by positivity) hc 4).trans f
  have hv := e H hw
  have hm := m k hk H hw fast
  subst T
  refine (enclosing hh hn b c fast S hξ hs).trans ?_
  push_cast at hv ha hm ⊢
  calc
    _ ≤ (((2:ℝ)^k)^(t/2)*((2:ℝ)^k)^(t/2)*((2:ℝ)^k)^(2*g+t))/(2:ℝ)^k := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul hv ha (by positivity) (by positivity)) hm (by positivity)
          (by positivity)) (by positivity)
    _ = _ := by
      rw [← rpow_add (by positivity),← rpow_add (by positivity),
        ← Real.rpow_sub_one (by positivity), show t/2+t/2+(2*g+t)-1=2*g+2*t-1 by ring]

theorem ceiling_limit {N : ℕ} (hn : 1 < N) : 2^Nat.clog 2 N ≤ 2*N := by
  have h := Nat.pow_pred_clog_lt_self 2 hn
  have e : (Nat.clog 2 N).pred+1 = Nat.clog 2 N :=
    Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) hn)
  calc
    _ = 2^((Nat.clog 2 N).pred+1) := by rw [e]
    _ ≤ _ := by rw [pow_succ]; omega

/-- Stronger uniform rate. For every power-log horizon with exponent g below
one half both schedules give an error of at most N to the power g−1/2+t.
The threshold is independent of the window, the prescription and the input. -/
theorem uniform_selector {g t : ℝ} (hg : 0 ≤ g) (ht : 0<t) (hu : g+t < 1/2) (S : Finset ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, 0<H → (H:ℝ) ≤ (log N)^g →
      ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
        errorTV H N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(g+t-1/2) := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (dyadic_estimate hg ht hu S)
  filter_upwards [eventually_ge_atTop N₀,eventually_gt_atTop 1]
    with N hn hN H hh hw fast ξ h hξ hs
  let k := Nat.clog 2 N
  let T := 2^k
  have hNT : N≤T := Nat.le_pow_clog (by decide) N
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hNT' : (N:ℝ) ≤ T := by exact_mod_cast hNT
  have he : (H:ℝ) ≤ (log T)^g := hw.trans (rpow_le_rpow
    (log_nonneg (by exact_mod_cast hN.le)) (log_le_log hp hNT') hg)
  have hb := h₀ T (hn.trans hNT) k rfl H hh he N (by omega) hNT (ceiling_limit hN) fast ξ h hξ hs
  apply le_of_sq_le_sq _ (by positivity)
  refine hb.trans ((rpow_le_rpow_of_nonpos hp hNT' (by linarith)).trans_eq ?_)
  rw [← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat,
    show (g+t-1/2)*2=2*g+2*t-1 by ring]

/-- In particular, no sequence of horizons needs to be supplied to the rule. -/
theorem subpower_selector (H : ℕ → ℕ) (hH : ∀ N, 0<H N)
    (hu : ∀ r : ℝ, 0 < r → ∀ᶠ N : ℕ in atTop, (H N:ℝ) ≤ (log N)^r)
    (S : Finset ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
      errorTV (H N) N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(-1/2+ε) := by
  let r := min (ε/2) (1/8)
  have hr : 0<r := by unfold r; positivity
  have hw : r+r < 1/2 := by linarith [show r≤1/8 from min_le_right _ _]
  filter_upwards [uniform_selector hr.le hr hw S, hu _ hr,eventually_ge_atTop 1]
    with N hb hN hp fast ξ h hξ hs
  exact (hb _ (hH N) hN fast ξ h hξ hs).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by linarith [show r≤ε/2 from min_le_left _ _]))

theorem fixed_selector {H : ℕ} (hH : 0<H) (S : Finset ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
      errorTV H N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(-1/2+ε) := by
  refine subpower_selector (fun _ => H) (fun _ => hH) (fun r hr => ?_) S he
  exact ((tendsto_rpow_atTop hr).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (H:ℝ))

end
end TraceCorrelations
end
