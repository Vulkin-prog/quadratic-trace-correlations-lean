module

public import TraceCorrelations.Masks

/-! # Eliminating the common origin by an integral identity -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


/-- The shared modulus need not be prime. -/
theorem divided_pair {x s d e q : ℤ} (h : q ∣ x^2-d) (k : q ∣ (x+s)^2-e) :
    q ∣ (e-d-s^2)^2-4*s^2*d := by
  have id : (e-d-s^2)^2-4*s^2*d =
      (e-d-s^2+2*s*x)*((x^2-d)-((x+s)^2-e))+4*s^2*(x^2-d) := by ring
  rw [id]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_sub h k) _) (dvd_mul_of_dvd_right h _)

theorem elim_dvd {i j : Label} {p n : ℕ} (hi : i.2 ∈ D) (hj : j.2 ∈ D)
    (h : p ∣ obs n i) (g : p ∣ obs n j) : p ∣ (elim i j).natAbs := by
  rw [← Int.ofNat_dvd, (obs_ok hi n).2] at h
  rw [← Int.ofNat_dvd, (obs_ok hj n).2] at g
  have e : (point i n:ℤ)+(j.1-i.1 : ℤ) = point j n := by unfold point; omega
  have ht : (p:ℤ) ∣ elim i j :=
    divided_pair (s:=(j.1:ℤ)-i.1) h (by rw [e]; exact g)
  exact Int.natAbs_dvd_natAbs.mpr ht

theorem elim_small : ∀ t ∈ range 5, ∀ d ∈ D, ∀ e ∈ D,
    (e-d-(t:ℤ)^2)^2-4*(t:ℤ)^2*d = 0 → t = 0 ∧ d=e := by decide

theorem elim_zero {i j : Label} (hi : i.2 ∈ D) (hj : j.2 ∈ D) (h : elim i j = 0) :
    i = j := by
  let t := ((j.1:ℤ)-i.1).natAbs
  have eq : (j.2-i.2-(t:ℤ)^2)^2-4*(t:ℤ)^2*i.2 = 0 := by
    unfold t
    rw [Int.natCast_natAbs, sq_abs]
    exact h
  obtain ⟨a,b,_⟩ := d_bounds hi
  obtain ⟨c,d,_⟩ := d_bounds hj
  have ht : t ∈ range 5 := by
    rw [mem_range]
    by_contra! u
    have l : 5 ≤ (t:ℤ) := by omega
    have l' : 25 ≤ (t:ℤ)^2 := by nlinarith
    have hy : 4*(t:ℤ)^2*i.2 ≤ 8*(t:ℤ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg (t:ℤ))]
    nlinarith [mul_nonneg (show 0 ≤ (t:ℤ)^2-4-(j.2-i.2-(t:ℤ)^2) by omega)
      (show 0 ≤ -((t:ℤ)^2-4)-(j.2-i.2-(t:ℤ)^2) by omega)]
  obtain ⟨h0,e⟩ := elim_small t ht _ hi _ hj eq
  exact Prod.ext (by unfold t at h0; omega) e

theorem elim_le {H : ℕ} {i j : Label} (hi : i ∈ window H) (hj : j ∈ window H) :
    (elim i j).natAbs ≤ (H+2)^4 := by
  obtain ⟨u,a⟩ := win.mp hi
  obtain ⟨v,b⟩ := win.mp hj
  obtain ⟨c,d,_⟩ := d_bounds a
  obtain ⟨e,f,_⟩ := d_bounds b
  let s := (j.1:ℤ)-i.1
  have h : s^2 ≤ (H:ℤ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ H+s by unfold s; omega)
      (show 0 ≤ H-s by unfold s; omega)]
  have g : |j.2-i.2-s^2| ≤ (H:ℤ)^2+4 := abs_le.mpr (by have := sq_nonneg s; omega)
  have l : (j.2-i.2-s^2)^2 ≤ ((H:ℤ)^2+4)^2 := by nlinarith [sq_abs (j.2-i.2-s^2)]
  zify
  change |(j.2-i.2-s^2)^2-4*s^2*i.2| ≤ _
  apply abs_le.mpr
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg s),
      mul_le_mul_of_nonneg_left d (sq_nonneg s),show 0≤(H:ℤ)^3 by positivity,
      sq_nonneg (j.2-i.2-s^2)]

end
end TraceCorrelations
end
