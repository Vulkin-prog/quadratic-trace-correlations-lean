module

public import TraceCorrelations.Elimination

/-! # A longer collision-free range with no residue restriction -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem triple_dvd {x a b d e f q : ℤ} (h : q ∣ x^2-d) (k : q ∣ (x+a)^2-e)
    (l : q ∣ (x+a+b)^2-f) : q ∣ triple a b d e f := by
  rw [show triple a b d e f = b*(x^2-d)+a*((x+a+b)^2-f)-(a+b)*((x+a)^2-e) by
    unfold triple; ring]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right l _))
    (dvd_mul_of_dvd_right k _)

theorem triple_bounds {a b d e f : ℤ} (ha : 0<a) (hb : 0<b)
    (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D) :
    (a*b-4)*(a+b) ≤ triple a b d e f ∧
    4*triple a b d e f ≤ (a+b)^3+16*(a+b) := by
  obtain ⟨d1,d2,_⟩ := d_bounds hd
  obtain ⟨e1,e2,_⟩ := d_bounds he
  obtain ⟨f1,f2,_⟩ := d_bounds hf
  unfold triple
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr d2) hb.le, mul_nonneg (sub_nonneg.mpr e1)
      (add_pos ha hb).le, mul_nonneg (sub_nonneg.mpr f2) ha.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr d1) hb.le, mul_nonneg (sub_nonneg.mpr e2)
      (add_pos ha hb).le, mul_nonneg (sub_nonneg.mpr f1) ha.le,
      mul_nonneg (sq_nonneg (a-b)) (add_pos ha hb).le]

/-- One integer contains every exceptional resultant. -/
theorem short_table : ∀ a ∈ Icc 1 4, ∀ b ∈ Icc 1 4,
    ∀ d ∈ D, ∀ e ∈ D, ∀ f ∈ D, triple a b d e f = 0 →
      ((e-d-a^2)^2-4*a^2*d).natAbs ∣ 4896 := by
  decide

theorem escaped {q : ℕ} (hp : q.Prime) (hq : 17<q) : ¬q ∣ 4896 := by
  intro h
  rw [show 4896 = 2^5 * 3^2 * 17 by decide,hp.dvd_mul,hp.dvd_mul] at h
  rcases h with (h|h)|h
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide) h
    omega

/-- A triple collision of span s forces s³ + 16s ≥ 4q. -/
theorem triple_span {x a b d e f : ℤ} {q : ℕ} (hp : q.Prime) (hq : 17<q)
    (ha : 0<a) (hb : 0<b) (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (h : (q:ℤ) ∣ x^2-d) (k : (q:ℤ) ∣ (x+a)^2-e) (l : (q:ℤ) ∣ (x+a+b)^2-f) :
    4*(q:ℤ) ≤ (a+b)^3+16*(a+b) := by
  have hm := triple_dvd h k l
  obtain ⟨hl,hu⟩ := triple_bounds ha hb hd he hf
  have hs := add_pos ha hb
  have h0 : triple a b d e f ≠ 0 := by
    intro hz
    have hw : a*b ≤ 4 := le_of_sub_nonpos
      (nonpos_of_mul_nonpos_left (hl.trans_eq hz) hs)
    have ha' : a ∈ Icc 1 (4:ℤ) := mem_Icc.mpr ⟨by omega,by nlinarith⟩
    have hb' : b ∈ Icc 1 (4:ℤ) := mem_Icc.mpr ⟨by omega,by nlinarith⟩
    apply escaped hp hq
    apply dvd_trans _ (short_table a ha' b hb' d hd e he f hf hz)
    simpa using Int.natAbs_dvd_natAbs.mpr (divided_pair h k)
  rcases lt_or_gt_of_ne h0 with hn|hn
  · have := Int.le_of_dvd (neg_pos.mpr hn) (dvd_neg.mpr hm)
    nlinarith [mul_pos (mul_pos ha hb) hs,pow_pos hs 3]
  · linarith [Int.le_of_dvd hn hm]

end
end TraceCorrelations
end
