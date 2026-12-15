module

public import TraceCorrelations.Limits

/-! # Prime cylinders and all limits on one common subsequence -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


/-- Convergence along any sequence tending to infinity transfers to the
joint law. Taking the identity gives ordinary convergence. -/
theorem joint_of_input {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {ν : Finset Label → ℝ}
    (hn : ∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V) atTop (𝓝 (ν V))) :
    ∀ U ∈ cube H, ∀ V ∈ cube H,
      Tendsto (fun k => joint H (j k) f g U V) atTop (𝓝 (coupling H ν U V)) := by
  intro U hu V hv
  have e := ((atom_limit he hu hv).comp hj).add ((hn _ (xor_closed hu hv)).div_const (size H))
  simpa only [coupling,Function.comp_def,sub_add_cancel,zero_add] using e

/-- Conversely a converging joint law determines the input limit along
the very same sequence. One row suffices. -/
theorem input_of_joint {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {ρ : Finset Label → Finset Label → ℝ}
    (hr : ∀ U ∈ cube H, ∀ V ∈ cube H,
      Tendsto (fun k => joint H (j k) f g U V) atTop (𝓝 (ρ U V))) :
    (∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V) atTop (𝓝 (ρ ∅ V * size H))) ∧
    ∀ U ∈ cube H, ∀ V ∈ cube H,
      ρ U V = coupling H (fun W => ρ ∅ W * size H) U V := by
  have h0 : ∅ ∈ cube H := by simp [cube]
  have hn : ∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V)
      atTop (𝓝 (ρ ∅ V * size H)) := by
    intro V hv
    have e := ((hr ∅ h0 V hv).sub ((atom_limit he h0 hv).comp hj)).mul_const (size H)
    simpa [Function.comp_def,coupling, xorWord, (size_pos H).ne'] using e
  exact ⟨hn,fun U hu V hv => tendsto_nhds_unique (hr U hu V hv)
    (joint_of_input he hj hn U hu V hv)⟩

/-- Proposition 8.1 as an equivalence for an arbitrary candidate joint law.
No limit assumption on the given source. -/
theorem cluster_iff {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (ρ : Finset Label → Finset Label → ℝ) :
    (∀ U ∈ cube H, ∀ V ∈ cube H, Tendsto (fun k => joint H (j k) f g U V) atTop (𝓝 (ρ U V))) ↔
    ∃ ν : Finset Label → ℝ,
      (∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V) atTop (𝓝 (ν V))) ∧
      ∀ U ∈ cube H, ∀ V ∈ cube H, ρ U V = coupling H ν U V := by
  constructor
  · intro hr
    exact ⟨_,input_of_joint he hj hr⟩
  · rintro ⟨ν,hn,hρ⟩ U hu V hv
    rw [hρ U hu V hv]
    exact joint_of_input he hj hn _ hu _ hv

theorem eventually_agree {X : Type} [TopologicalSpace X] {h : X → ℕ → ℝ}
    (hh : ∀ x, Source (h x)) (hc : ∀ p, Nat.Prime p → Continuous (fun x => h x p))
    (B : ℕ) (x : X) : ∀ᶠ y in 𝓝 x, agree B (h x) (h y) := by
  have A : ∀ᶠ y in 𝓝 x, ∀ p ∈ range (B+1), Nat.Prime p → h x p = h y p := by
    apply (Finset.eventually_all _).mpr
    intro p _
    by_cases hp : Nat.Prime p
    · have h1 := (hc p hp).continuousAt (x:=x)
      rcases (hh x).1 p hp.pos with e|e
      · filter_upwards [continuousAt_const.eventually_lt h1 (show 0 < h x p by linarith)] with y hy
        intro _
        change _ < _ at hy
        rcases (hh y).1 p hp.pos with u|u <;> linarith
      · filter_upwards [h1.eventually_lt continuousAt_const (show h x p < 0 by linarith)] with y hy
        intro _
        change _ < _ at hy
        rcases (hh y).1 p hp.pos with u|u <;> linarith
    · simp [hp]
  exact A.mono fun _ hy p hp => hy p (mem_range.mpr (by omega))

/-- Product-topology continuity for both output prime-sign arrays,
tested on every family of sources continuous at the input primes. -/
theorem continuous_selection {X : Type} [TopologicalSpace X] {h : X → ℕ → ℝ}
    (hh : ∀ x, Source (h x)) (hc : ∀ p, Nat.Prime p → Continuous (fun x => h x p))
    (fast : Bool) (S : Finset ℕ) (ξ : ℕ → ℝ) :
    Continuous (fun x (p : {n : ℕ // Nat.Prime n}) => F fast S ξ (h x) p) ∧
    Continuous (fun x (p : {n : ℕ // Nat.Prime n}) => G fast S ξ (h x) p) := by
  constructor <;> apply continuous_pi_iff.mpr <;> intro p <;>
    apply continuous_iff_continuousAt.mpr <;> intro x
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_agree hh hc (query fast p) x] with y e
    exact (finite_use (hh x) (hh y) e S ξ).1 p le_rfl p.property
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_agree hh hc (query fast p) x] with y e
    exact (finite_use (hh x) (hh y) e S ξ).2 p le_rfl p.property

end
end TraceCorrelations
end
