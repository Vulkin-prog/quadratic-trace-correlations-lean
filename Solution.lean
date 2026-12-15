module

public import TraceCorrelations

/-! # Proofs of the advertised statements -/

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section

/-- There are three coordinates for each shift. -/
theorem Results.width  (H : ℕ) : #(window H) = 3*H :=
  TraceCorrelations.width H

/-- The natural observation represents the positive integer quadratic. -/
theorem Results.obs_ok  {i : Label} (hi : i.2 ∈ D) (n : ℕ) :
    0 < obs n i ∧ (obs n i : ℤ) = (point i n : ℤ)^2-i.2 :=
  TraceCorrelations.obs_ok hi n

/-- A test product is always positive on the window. -/
theorem Results.value_pos  {H : ℕ} {J : Finset Label} (hJ : J ⊆ window H) (n : ℕ) :
    0 < value J n :=
  TraceCorrelations.value_pos hJ n

/-- Strip an odd-valuation mask to obtain a square. -/
theorem Results.mask_decompose  {m : ℕ} (hm : 0 < m) :
    ∃ b : ℕ, 0 < b ∧ b^2*(∏ p ∈ mask m, p) = m :=
  TraceCorrelations.mask_decompose hm

/-- A common mask makes the product square. -/
theorem Results.mask_pair  {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : mask m = mask n) :
    ∃ z : ℕ, z^2 = m*n :=
  TraceCorrelations.mask_pair hm hn e

/-- A single trace has no repeated square class within a dyadic shell. -/
theorem Results.dyadic_gap  {x y d z : ℤ} (hd : d ∈ D) (hx : 2 ≤ x) (hy : x < y)
    (hz : 0 ≤ z) (e : z^2 = (x^2-d)*(y^2-d)) : 2*x < y :=
  TraceCorrelations.dyadic_gap hd hx hy hz e

/-- The shell index and the full mask identify the origin. -/
theorem Results.shell_injective  {i : Label} (hd : i.2 ∈ D) :
    Function.Injective (fun n => (mask (obs n i), Nat.log 2 (point i n))) :=
  TraceCorrelations.shell_injective hd

/-- A common divisor of two observations divides the resultant. -/
theorem Results.divided_pair  {x s d e q : ℤ} (h : q ∣ x^2-d) (k : q ∣ (x+s)^2-e) :
    q ∣ (e-d-s^2)^2-4*s^2*d :=
  TraceCorrelations.divided_pair h k

/-- Common prime support is confined to the resultant. -/
theorem Results.elim_dvd  {i j : Label} {p n : ℕ} (hi : i.2 ∈ D) (hj : j.2 ∈ D)
    (h : p ∣ obs n i) (g : p ∣ obs n j) : p ∣ (elim i j).natAbs :=
  TraceCorrelations.elim_dvd hi hj h g

/-- Distinct labels have a nonzero resultant. -/
theorem Results.elim_zero  {i j : Label} (hi : i.2 ∈ D) (hj : j.2 ∈ D) (h : elim i j = 0) :
    i = j :=
  TraceCorrelations.elim_zero hi hj h

/-- A window bound for the nonzero resultants. -/
theorem Results.elim_le  {H : ℕ} {i j : Label} (hi : i ∈ window H) (hj : j ∈ window H) :
    (elim i j).natAbs ≤ (H+2)^4 :=
  TraceCorrelations.elim_le hi hj

/-- Elimination for three consecutive gaps. -/
theorem Results.triple_dvd  {x a b d e f q : ℤ} (h : q ∣ x^2-d) (k : q ∣ (x+a)^2-e)
    (l : q ∣ (x+a+b)^2-f) : q ∣ triple a b d e f :=
  TraceCorrelations.triple_dvd h k l

/-- Cubic bounds retaining the actual span. -/
theorem Results.triple_bounds  {a b d e f : ℤ} (ha : 0<a) (hb : 0<b)
    (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D) :
    (a*b-4)*(a+b) ≤ triple a b d e f ∧
    4*triple a b d e f ≤ (a+b)^3+16*(a+b) :=
  TraceCorrelations.triple_bounds ha hb hd he hf

/-- One integer contains every exceptional resultant. -/
theorem Results.short_table  : ∀ a ∈ Icc 1 4, ∀ b ∈ Icc 1 4,
    ∀ d ∈ D, ∀ e ∈ D, ∀ f ∈ D, triple a b d e f = 0 →
      ((e-d-a^2)^2-4*a^2*d).natAbs ∣ 4896 :=
  TraceCorrelations.short_table

/-- The exceptional resultants have no prime divisor above seventeen. -/
theorem Results.escaped  {q : ℕ} (hp : q.Prime) (hq : 17<q) : ¬q ∣ 4896 :=
  TraceCorrelations.escaped hp hq

/-- A triple collision of span s forces s³ + 16s ≥ 4q. -/
theorem Results.triple_span  {x a b d e f : ℤ} {q : ℕ} (hp : q.Prime) (hq : 17<q)
    (ha : 0<a) (hb : 0<b) (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (h : (q:ℤ) ∣ x^2-d) (k : (q:ℤ) ∣ (x+a)^2-e) (l : (q:ℤ) ∣ (x+a+b)^2-f) :
    4*(q:ℤ) ≤ (a+b)^3+16*(a+b) :=
  TraceCorrelations.triple_span hp hq ha hb hd he hf h k l

/-- A sufficient condition approaching a factor 4^(1/3) longer than the
published horizon. It does not assume q ≡ 1 mod 8. -/
theorem Results.no_triple  {q H : ℕ} (hp : q.Prime) (hq : 17<q)
    (hH : (H-1)^3+16*(H-1) < 4*q) (x : ℤ) : #(zeros q H x) ≤ 2 :=
  TraceCorrelations.no_triple hp hq hH x

/-- In particular the full cube-root window of Lemma 5.1 is valid. -/
theorem Results.cube_root_window  {q H : ℕ} (hp : q.Prime) (hq : 17<q)
    (hH : H^3 ≤ q) (x : ℤ) : #(zeros q H x) ≤ 2 :=
  TraceCorrelations.cube_root_window hp hq hH x

/-- One label can use only primes in the common pool. -/
theorem Results.in_pool  {H n : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S : Finset ℕ) :
    mask (obs n i) ⊆ pool S (cls S (value J n)) J i :=
  TraceCorrelations.in_pool hJ hi S

/-- The same pool covers the entire fibre. -/
theorem Results.pool_fibre  {H T n : ℕ} {J : Finset Label} {i : Label} {S b : Finset ℕ}
    (hJ : J ⊆ window H) (hi : i ∈ J) (hn : n ∈ fibre T S J b) :
    mask (obs n i) ∈ small (pool S b J i) ((T+H+2)^2) :=
  TraceCorrelations.pool_fibre hJ hi hn

/-- An injection into a dyadic index and a small subset. -/
theorem Results.small_fibre  {H T : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S b : Finset ℕ) :
    #(fibre T S J b) ≤ #(small (pool S b J i) ((T+H+2)^2)) * (Nat.log 2 (T+H)+1) :=
  TraceCorrelations.small_fibre hJ hi S b

/-- A uniform bound for the size of the prime pool. -/
theorem Results.pool_size  {H T n : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S : Finset ℕ) (hn : n ∈ range T) :
    #(pool S (cls S (value J n)) J i) ≤ #S + 18*H*(Nat.log 2 (T+H+2)+1) :=
  TraceCorrelations.pool_size hJ hi S hn

/-- A finite Rankin estimate for subsets of prescribed product size. -/
theorem Results.rankin  (P : Finset ℕ) (X : ℕ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    (#(small P X) : ℝ) ≤ (X:ℝ)^s * exp (y+1+#P / y^s) :=
  TraceCorrelations.rankin P X hs hy

/-- A quantitative estimate for each exterior class. -/
theorem Results.fibre_rankin  {H T n : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S : Finset ℕ) (hn : n ∈ range T)
    {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    (#(fibre T S J (cls S (value J n))) : ℝ) ≤
      ((T+H+2:ℝ)^2)^s * exp (y+1+((#S:ℝ)+18*H*(Nat.log 2 (T+H+2)+1:ℝ))/y^s) *
      (Nat.log 2 (T+H)+1:ℝ) :=
  TraceCorrelations.fibre_rankin hJ hi S hn hs hy

/-- An explicit finite estimate for maximum multiplicity. -/
theorem Results.mult_rankin  (H T : ℕ) (S : Finset ℕ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    (mult H T S : ℝ) ≤
      ((T+H+2:ℝ)^2)^s * exp (y+1+((#S:ℝ)+18*H*(Nat.log 2 (T+H+2)+1:ℝ))/y^s) *
      (Nat.log 2 (T+H)+1:ℝ) :=
  TraceCorrelations.mult_rankin H T S hs hy

/-- A convenient exponential form of the multiplicity estimate. -/
theorem Results.mult_envelope  {H T : ℕ} {S : Finset ℕ} {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y)
    (hT : 2 ≤ T) (hH : H ≤ T) (hl : 1 ≤ log T)
    (ha : (#S:ℝ)+180*H*log T ≤ y*y^s) :
    (mult H T S:ℝ) ≤ (4:ℝ)^(2*s)*T^(2*s) * exp (2*y+1) * (10*log T) :=
  TraceCorrelations.mult_envelope hs hy hT hH hl ha

/-- Uniform power-log extension of Lemma 6.1. Neither prime set nor horizon
is required to be chosen before the observation scale. -/
theorem Results.power_windows  {g ε : ℝ} (hg : 0 ≤ g) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log T)^g →
      ∀ S : Finset ℕ, (#S:ℝ) ≤ (log T)^g*log T →
        (mult H T S:ℝ) ≤ (T:ℝ)^(2*g+ε) :=
  TraceCorrelations.power_windows hg he

/-- The maximum lies between one and the sample size. -/
theorem Results.mult_bounds  {T H : ℕ} (S : Finset ℕ) (hT : 0<T) (hH : 0<H) :
    1 ≤ mult H T S ∧ mult H T S ≤ T :=
  TraceCorrelations.mult_bounds S hT hH

/-- The conclusion of Lemma 6.1 for all subpower functions of log T,
including fixed windows and arbitrary powers of log log T. -/
theorem Results.subpower_windows  (H : ℕ → ℕ) (S : Finset ℕ)
    (hH : ∀ r : ℝ, 0 < r → ∀ᶠ T : ℕ in atTop, (H T:ℝ) ≤ (log T)^r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (mult (H T) T S:ℝ) ≤ (T:ℝ)^ε :=
  TraceCorrelations.subpower_windows H S hH he

/-- Fixed windows have subpower multiplicity. -/
theorem Results.fixed_windows  (H : ℕ) (S : Finset ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (mult H T S:ℝ) ≤ (T:ℝ)^ε :=
  TraceCorrelations.fixed_windows H S he

/-- The original moving-window conclusion of Lemma 6.1. -/
theorem Results.moving_windows  (H : ℕ → ℕ) (S : Finset ℕ)
    (hH : (fun T => (H T:ℝ)) =o[atTop] (fun T => log (log T)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (mult (H T) T S:ℝ) ≤ (T:ℝ)^ε :=
  TraceCorrelations.moving_windows H S hH he

/-- Linear box bounds sum over dyadic levels. -/
theorem Results.tree_bound  {G : ℕ → ℕ → ℝ} {B : ℝ} {T : ℕ}
    (h : ∀ t d, t+d ≤ T → box G t d ≤ d*B) (k t : ℕ) (ht : t+2^k ≤ T) :
    tree G k t ≤ (k+1:ℝ)*2^k*B :=
  TraceCorrelations.tree_bound h k t ht

/-- The dyadic tree respects the binary averaging identity. -/
theorem Results.tree_pair  {G F L : ℕ → ℕ → ℝ} (h : ∀ n m, G n m + F n m = 2 * L n m)
    (k t : ℕ) : tree G k t + tree F k t = 2 * tree L k t :=
  TraceCorrelations.tree_pair h k t

/-- One tree controls every prefix. -/
theorem Results.dyadic_prefix  (u : ℕ → ℝ) {N k : ℕ} (h : N ≤ 2^k) (t : ℕ) :
    (∑ n ∈ Ico t (t+N), u n)^2 ≤ (k+1:ℝ)*tree (tensor u) k t :=
  TraceCorrelations.dyadic_prefix u h t

/-- Class sums satisfy the same prefix inequality. -/
theorem Results.dyadic_classes  {α : Type} {C : ℕ → α} {A : Finset α}
    (hC : ∀ n, C n ∈ A) (u : ℕ → ℝ) {k N : ℕ} (h : N ≤ 2^k) :
    (∑ a ∈ A, (∑ n ∈ range N, if C n = a then u n else 0)^2) ≤
      (k+1:ℝ)*tree (blocks C u) k 0 :=
  TraceCorrelations.dyadic_classes hC u h

/-- Odd-prime evaluation preserves the two possible signs. -/
theorem Results.sign_binary  {a : ℕ → ℝ} (ha : Binary a) : Binary (signAt a) :=
  TraceCorrelations.sign_binary ha

/-- The extension is completely multiplicative on positive integers. -/
theorem Results.sign_source  {a : ℕ → ℝ} (ha : Binary a) : Source (signAt a) :=
  TraceCorrelations.sign_source ha

/-- Extension agrees on primes. -/
theorem Results.sign_prime  (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : signAt a p = a p :=
  TraceCorrelations.sign_prime a hp

/-- Effect of a single flip on a product. -/
theorem Results.sign_flip  (p : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    signAt (flipAt p a) m = if p ∈ mask m then -signAt a m else signAt a m :=
  TraceCorrelations.sign_flip p a m

/-- Walsh characters test the parity of observation products. -/
theorem Results.tests  {H : ℕ} {J : Finset Label} (hJ : J ⊆ window H) {h : ℕ → ℝ} (hh : Source h)
    (n : ℕ) : walsh (word H h n) J = h (value J n) :=
  TraceCorrelations.tests hJ hh n

/-- Exact count of nontrivial tests. -/
theorem Results.probes_card  (H : ℕ) : #(probes H) = 2^(3*H)-1 :=
  TraceCorrelations.probes_card H

/-- All conditional energies are nonnegative. -/
theorem Results.energy_pos  (S : Finset ℕ) (h a : ℕ → ℝ) (H k : ℕ) :
    0 ≤ energy S h a H k :=
  TraceCorrelations.energy_pos S h a H k

/-- Bound for the initial conditional energy. -/
theorem Results.normalized  (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ} (ha : Binary a) (H k : ℕ) :
    energy S h a H k ≤ workFactor H k * mult H (2^k) S :=
  TraceCorrelations.normalized S h ha H k

/-- The two sign extensions average to the parent. -/
theorem Results.branch  {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (h a : ℕ → ℝ) (H k : ℕ) :
    energy (insert p S) h a H k + energy (insert p S) h (flipAt p a) H k =
      2*energy S h a H k :=
  TraceCorrelations.branch hp h a H k

/-- The price of delaying a test by a fixed number of decisions. -/
theorem Results.delayed  (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ} (ha : Binary a)
    (r H k : ℕ) :
    energy (fixed S r) h a H k ≤ workFactor H k * ((2:ℝ)^r * mult H (2^k) S) :=
  TraceCorrelations.delayed S h ha r H k

/-- Conditional energy agrees with the realized value at a finite depth. -/
theorem Results.settled  {H k r : ℕ} {a b : ℕ → ℝ}
    (h : ℕ → ℝ) (S : Finset ℕ) (hr : (2^k+H+2)^2 < r)
    (he : ∀ p < r, a p = b p) :
    energy (fixed S r) h a H k = actual h b H k :=
  TraceCorrelations.settled h S hr he

/-- The reserve covers each newly activated batch. -/
theorem Results.bill_bound  (fast : Bool) (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ}
    (ha : Binary a) (s : ℕ) :
    bill fast S h a s (opening fast s) ≤ reserve s :=
  TraceCorrelations.bill_bound fast S h ha s

/-- The branching identity includes prescribed steps. -/
theorem Results.energy_children  (S : Finset ℕ) (h a : ℕ → ℝ) (p H k : ℕ) :
    energy (fixed S (p+1)) h a H k + energy (fixed S (p+1)) h (other S p a) H k =
      2*energy (fixed S p) h a H k :=
  TraceCorrelations.energy_children S h a p H k

/-- A newly reserved fee pays for either calendar. -/
theorem Results.cost_children  (fast : Bool) (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ}
    (ha : Binary a) (p : ℕ) :
    cost fast S h a (p+1) + cost fast S h (other S p a) (p+1) ≤
      2*(cost fast S h a p + reserve p) :=
  TraceCorrelations.cost_children fast S h ha p

/-- The running cost never exceeds the finite sum of reserves. -/
theorem Results.no_drift  (fast : Bool) (S : Finset ℕ) {ξ : ℕ → ℝ} (hξ : Binary ξ) (h : ℕ → ℝ)
    (p : ℕ) : cost fast S h (table fast S ξ h p) p ≤ ∑ s ∈ range p, reserve s :=
  TraceCorrelations.no_drift fast S hξ h p

/-- A decided coordinate cannot be changed later. -/
theorem Results.frozen  (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) {q r : ℕ} (hqr : q < r) :
    table fast S ξ h r q = chosen fast S ξ h q :=
  TraceCorrelations.frozen fast S ξ h hqr

/-- Prescribed coordinates are always respected. -/
theorem Results.honored  (fast : Bool) {S : Finset ℕ} (ξ h : ℕ → ℝ) {q : ℕ} (hq : q ∈ S) :
    chosen fast S ξ h q = ξ q :=
  TraceCorrelations.honored fast ξ h hq

/-- Both factors are sources with their prescribed product and prime signs. -/
theorem Results.factors  (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    Source (F fast S ξ h) ∧ Source (G fast S ξ h) ∧
    (∀ p ∈ S, Nat.Prime p → F fast S ξ h p = ξ p) ∧
    ∀ m, 0<m → F fast S ξ h m * G fast S ξ h m = h m :=
  TraceCorrelations.factors fast S hξ hh

/-- Each activated test has a permanent bound. -/
theorem Results.realized  {s H k : ℕ} (hw : fits s H k) (fast : Bool) (S : Finset ℕ)
    {ξ : ℕ → ℝ} (hξ : Binary ξ) (h : ℕ → ℝ) :
    actual h (chosen fast S ξ h) H k ≤ divisor fast S s H k :=
  TraceCorrelations.realized hw fast S hξ h

/-- The batch formula includes the requested test. -/
theorem Results.batch_covers  {H : ℕ} (hH : 0<H) (k : ℕ) : fits (batch H k) H k :=
  TraceCorrelations.batch_covers hH k

/-- Uniform control of the overshoot. -/
theorem Results.batch_limit  (H k : ℕ) :
    4^(batch H k) ≤ max (2^H) (2*(k+1)) ∧ 4^(batch H k) ≤ max (4*H+1) (2*(k+1)) :=
  TraceCorrelations.batch_limit H k

/-- A second estimate for the overshoot. -/
theorem Results.batch_square  {H : ℕ} (hH : 0<H) (k : ℕ) :
    (16:ℝ)^(batch H k) ≤ 2^(2*H)*(k+1:ℝ)^2 :=
  TraceCorrelations.batch_square hH k

/-- Walsh orthogonality. -/
theorem Results.orthogonal  {H : ℕ} {U V : Finset Label} (hu : U ∈ cube H) (hv : V ∈ cube H) :
    ∑ J ∈ cube H, walsh U J * walsh V J = if U=V then size H else 0 :=
  TraceCorrelations.orthogonal hu hv

/-- Character inversion for one word. -/
theorem Results.walsh_delta  {H : ℕ} {U V : Finset Label} (hu : U ∈ cube H) (hv : V ∈ cube H) :
    ∑ J ∈ probes H, walsh U J * walsh V J = (if U=V then size H else 0)-1 :=
  TraceCorrelations.walsh_delta hu hv

/-- Exact finite Parseval identity. -/
theorem Results.parseval  (H : ℕ) (a : Finset Label → ℝ) :
    (∑ U ∈ cube H, (∑ J ∈ probes H, walsh U J*a J)^2) =
    size H * ∑ J ∈ probes H, a J^2 :=
  TraceCorrelations.parseval H a

/-- Applying the same sign mask twice is the identity. -/
theorem Results.xor_cancel  (U V : Finset Label) : xorWord U (xorWord U V) = V :=
  TraceCorrelations.xor_cancel U V

/-- Each sign translation permutes the cube. -/
theorem Results.xor_sum  {H : ℕ} {U : Finset Label} (hu : U ∈ cube H) (g : Finset Label → ℝ) :
    (∑ V ∈ cube H, g (xorWord U V)) = ∑ V ∈ cube H, g V :=
  TraceCorrelations.xor_sum hu g

/-- Products of sources act on words by symmetric difference. -/
theorem Results.word_mul  {f h : ℕ → ℝ} (hf : Source f) (hh : Source h) (H n : ℕ) :
    word H (fun m => h m*f m) n = xorWord (word H f n) (word H h n) :=
  TraceCorrelations.word_mul hf hh H n

/-- Reindex the joint empirical table. -/
theorem Results.law_recode  {f h : ℕ → ℝ} (hf : Source f) (hh : Source h) (H N : ℕ)
    (U V : Finset Label) :
    joint H N f (fun m => h m*f m) U (xorWord U V) = joint H N f h U V :=
  TraceCorrelations.law_recode hf hh H N U V

/-- The uniform masking error is unchanged by recoding. -/
theorem Results.error_recode  {f h : ℕ → ℝ} (hf : Source f) (hh : Source h) (H N : ℕ) :
    errorTV H N f (fun m => h m*f m) h =
      (∑ V ∈ cube H, ∑ U ∈ cube H, |residual H N f h U V|) / 2 :=
  TraceCorrelations.error_recode hf hh H N

/-- The canonical coupling preserves total variation exactly. -/
theorem Results.coupling_isometry  (H : ℕ) (ν ρ : Finset Label → ℝ) :
    tv H (coupling H ν) (coupling H ρ) = tvOne H ν ρ :=
  TraceCorrelations.coupling_isometry H ν ρ

/-- Nonconstant characters expand one residual. -/
theorem Results.expand_residual  {H N : ℕ} (hN : 0<N) {a : ℕ → ℝ} (ha : Binary a) (h : ℕ → ℝ)
    {U : Finset Label} (hu : U ∈ cube H) (V : Finset Label) :
    (∑ J ∈ probes H, walsh U J * sample H N a h V J) =
      size H*N*residual H N (signAt a) h U V :=
  TraceCorrelations.expand_residual hN ha h hu V

/-- The dyadic energy bounds all prefix samples simultaneously. -/
theorem Results.sample_total  {H N k : ℕ} (hN : N ≤ 2^k) (h a : ℕ → ℝ) :
    (∑ V ∈ cube H, ∑ J ∈ probes H, (sample H N a h V J)^2) ≤ (k+1:ℝ)*actual h a H k :=
  TraceCorrelations.sample_total hN h a

/-- Total variation by Parseval and the prefix energy. -/
theorem Results.discrepancy  {H N k : ℕ} (hN : 0<N) (ht : N ≤ 2^k) {a h : ℕ → ℝ}
    (ha : Binary a) (hh : Source h) :
    (2*N*errorTV H N (signAt a) (fun n => h n*signAt a n) h)^2 ≤
      size H * ((k+1:ℝ)*actual h a H k) :=
  TraceCorrelations.discrepancy hN ht ha hh

/-- Exact squared error bound at an arbitrary admissible batch. -/
theorem Results.exact_ticket  {H N k s : ℕ} (hN : 0<N) (ht : N ≤ 2^k) (hs : fits s H k)
    (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    (2*N*errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤
      size H*((k+1:ℝ)*divisor fast S s H k) :=
  TraceCorrelations.exact_ticket hN ht hs fast S hξ hh

/-- Explicit majorant for the batch normalization. -/
theorem Results.divisor_bound  (fast : Bool) (S : Finset ℕ) {H : ℕ} (hh : 0 < H) (k : ℕ) :
    size H*((k+1:ℝ)*divisor fast S (batch H k) H k) ≤
      4*(2^(9*H)*(k+1:ℝ)^4*2^k*mult H (2^k) (chargedSet fast S H k)) :=
  TraceCorrelations.divisor_bound fast S hh k

/-- A finite bound at any enclosing scale. -/
theorem Results.finite_selector  {H N k : ℕ} (hH : 0<H) (hN : 0<N) (ht : N ≤ 2^k)
    (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    ((N:ℝ)*errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤
      2^(9*H)*(k+1:ℝ)^4*2^k*mult H (2^k) (chargedSet fast S H k) :=
  TraceCorrelations.finite_selector hH hN ht fast S hξ hh

/-- Improved explicit bound on the doubled dyadic scale. -/
theorem Results.enclosing  {H N k : ℕ} (hH : 0<H) (hN : 0<N) (ht : N ≤ 2^k) (hl : 2^k ≤ 2*N)
    (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    (errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤
      2^(9*H+2)*(k+1:ℝ)^4*mult H (2^k) (chargedSet fast S H k)/(2:ℝ)^k :=
  TraceCorrelations.enclosing hH hN ht hl fast S hξ hh

/-- The activated primes fit the moving prescription bound. -/
theorem Results.charge_limit  (fast : Bool) (S : Finset ℕ) (H k : ℕ) :
    #(chargedSet fast S H k) ≤ #S + (4*H+1+2*(k+1)) :=
  TraceCorrelations.charge_limit fast S H k

/-- Stronger uniform rate. For every power-log horizon with exponent g below
one half both schedules give an error of at most N to the power g−1/2+t.
The threshold is independent of the window, the prescription and the input. -/
theorem Results.uniform_selector  {g t : ℝ} (hg : 0 ≤ g) (ht : 0<t) (hu : g+t < 1/2) (S : Finset ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, 0<H → (H:ℝ) ≤ (log N)^g →
      ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
        errorTV H N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(g+t-1/2) :=
  TraceCorrelations.uniform_selector hg ht hu S

/-- In particular, no sequence of horizons needs to be supplied to the rule. -/
theorem Results.subpower_selector  (H : ℕ → ℕ) (hH : ∀ N, 0<H N)
    (hu : ∀ r : ℝ, 0 < r → ∀ᶠ N : ℕ in atTop, (H N:ℝ) ≤ (log N)^r)
    (S : Finset ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
      errorTV (H N) N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(-1/2+ε) :=
  TraceCorrelations.subpower_selector H hH hu S he

/-- Uniform rate at a fixed horizon. -/
theorem Results.fixed_selector  {H : ℕ} (hH : 0<H) (S : Finset ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
      errorTV H N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(-1/2+ε) :=
  TraceCorrelations.fixed_selector hH S he

/-- Theorem 1.3 with the moving-window hypothesis of Corollary 7.4,
for two explicit calendars. The threshold is common to all input sources. -/
theorem Results.moving_selector  (H : ℕ → ℕ) (hH : ∀ N, 0<H N)
    (hu : (fun N => (H N:ℝ)) =o[atTop] (fun N => log (log N)))
    (S : Finset ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
      errorTV (H N) N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(-1/2+ε) :=
  TraceCorrelations.moving_selector H hH hu S he

/-- A delayed batch has horizon at most the prime index plus one. -/
theorem Results.faster  (p : ℕ) : reach true p ≤ p+1 :=
  TraceCorrelations.faster p

/-- The query bound covers every active observation. -/
theorem Results.active_obs  {fast : Bool} {p s k H n : ℕ} {i : Label} (he : opening fast s ≤ p)
    (hH : H ≤ 4^s) (hk : k < 2*4^s) (hn : n < 2^k) (hi : i ∈ window H) :
    obs n i ≤ query fast p :=
  TraceCorrelations.active_obs he hH hk hn hi

/-- A deterministic bound on all relevant prime queries. -/
theorem Results.finite_use  {fast : Bool} {p : ℕ} {h h' : ℕ → ℝ}
    (hh : Source h) (hg : Source h') (e : agree (query fast p) h h') (S : Finset ℕ)
    (ξ : ℕ → ℝ) :
    agree p (F fast S ξ h) (F fast S ξ h') ∧ agree p (G fast S ξ h) (G fast S ξ h') :=
  TraceCorrelations.finite_use hh hg e S ξ

/-- Empirical word mass equals one. -/
theorem Results.mass_one  (H : ℕ) {N : ℕ} (hN : 0<N) (h : ℕ → ℝ) :
    (∑ U ∈ cube H, empirical H N h U) = 1 :=
  TraceCorrelations.mass_one H hN h

/-- First marginal of the joint empirical distribution. -/
theorem Results.joint_first  (H N : ℕ) (f g : ℕ → ℝ) (U : Finset Label) :
    (∑ V ∈ cube H, joint H N f g U V) = empirical H N f U :=
  TraceCorrelations.joint_first H N f g U

/-- Second marginal of the joint empirical distribution. -/
theorem Results.joint_second  (H N : ℕ) (f g : ℕ → ℝ) (V : Finset Label) :
    (∑ U ∈ cube H, joint H N f g U V) = empirical H N g V :=
  TraceCorrelations.joint_second H N f g V

/-- First marginal of the synchronous target is uniform. -/
theorem Results.coupling_first  {H : ℕ} {ν : Finset Label → ℝ} (hν : (∑ V ∈ cube H, ν V) = 1)
    {U : Finset Label} (hu : U ∈ cube H) :
    (∑ V ∈ cube H, coupling H ν U V) = 1 / size H :=
  TraceCorrelations.coupling_first hν hu

/-- Second marginal of the synchronous target is uniform. -/
theorem Results.coupling_second  {H : ℕ} {ν : Finset Label → ℝ} (hν : (∑ V ∈ cube H, ν V) = 1)
    {U : Finset Label} (hu : U ∈ cube H) :
    (∑ V ∈ cube H, coupling H ν V U) = 1 / size H :=
  TraceCorrelations.coupling_second hν hu

/-- Both calendars track the empirical target. -/
theorem Results.tends_zero  {H : ℕ} (hH : 0<H) (fast : Bool) (S : Finset ℕ)
    {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    Tendsto (fun N => errorTV H N (F fast S ξ h) (G fast S ξ h) h) atTop (𝓝 0) :=
  TraceCorrelations.tends_zero hH fast S hξ hh

/-- Normality of both factors needs no limit law for the input. -/
theorem Results.both_normal  (fast : Bool) (S : Finset ℕ)
    {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    Normal (F fast S ξ h) ∧ Normal (G fast S ξ h) :=
  TraceCorrelations.both_normal fast S hξ hh

/-- Convergence along any sequence tending to infinity transfers to the
joint law. Taking the identity gives ordinary convergence. -/
theorem Results.joint_of_input  {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {ν : Finset Label → ℝ}
    (hn : ∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V) atTop (𝓝 (ν V))) :
    ∀ U ∈ cube H, ∀ V ∈ cube H,
      Tendsto (fun k => joint H (j k) f g U V) atTop (𝓝 (coupling H ν U V)) :=
  TraceCorrelations.joint_of_input he hj hn

/-- Conversely a converging joint law determines the input limit along
the very same sequence. One row suffices. -/
theorem Results.input_of_joint  {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {ρ : Finset Label → Finset Label → ℝ}
    (hr : ∀ U ∈ cube H, ∀ V ∈ cube H,
      Tendsto (fun k => joint H (j k) f g U V) atTop (𝓝 (ρ U V))) :
    (∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V) atTop (𝓝 (ρ ∅ V * size H))) ∧
    ∀ U ∈ cube H, ∀ V ∈ cube H,
      ρ U V = coupling H (fun W => ρ ∅ W * size H) U V :=
  TraceCorrelations.input_of_joint he hj hr

/-- Proposition 8.1 as an equivalence for an arbitrary candidate joint law.
No limit assumption on the given source. -/
theorem Results.cluster_iff  {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (ρ : Finset Label → Finset Label → ℝ) :
    (∀ U ∈ cube H, ∀ V ∈ cube H, Tendsto (fun k => joint H (j k) f g U V) atTop (𝓝 (ρ U V))) ↔
    ∃ ν : Finset Label → ℝ,
      (∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V) atTop (𝓝 (ν V))) ∧
      ∀ U ∈ cube H, ∀ V ∈ cube H, ρ U V = coupling H ν U V :=
  TraceCorrelations.cluster_iff he hj ρ

/-- Product-topology continuity for both output prime-sign arrays,
tested on every family of sources continuous at the input primes. -/
theorem Results.continuous_selection  {X : Type} [TopologicalSpace X] {h : X → ℕ → ℝ}
    (hh : ∀ x, Source (h x)) (hc : ∀ p, Nat.Prime p → Continuous (fun x => h x p))
    (fast : Bool) (S : Finset ℕ) (ξ : ℕ → ℝ) :
    Continuous (fun x (p : {n : ℕ // Nat.Prime n}) => F fast S ξ (h x) p) ∧
    Continuous (fun x (p : {n : ℕ // Nat.Prime n}) => G fast S ξ (h x) p) :=
  TraceCorrelations.continuous_selection hh hc fast S ξ

/-- Rational evaluation agrees with conditional energy. -/
theorem Results.cast_energy  (S : Finset ℕ) (h a : ℕ → ℚ) (H k : ℕ) :
    (qEnergy S h a H k : ℝ) = energy S (liftQ h) (liftQ a) H k :=
  TraceCorrelations.cast_energy S h a H k

/-- The rational score is exactly the real score at every depth, even for
nonbinary arrays. In particular all tie decisions are identical. -/
theorem Results.cast_cost  (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℚ) (r : ℕ) :
    (qCost fast S h a r : ℝ) = cost fast S (liftQ h) (liftQ a) r :=
  TraceCorrelations.cast_cost fast S h a r

/-- Exact correspondence between the program and the infinite construction
at each finite depth. -/
theorem Results.cast_table  (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℚ) (r : ℕ) :
    liftQ (qTable fast S ξ h r) = table fast S (liftQ ξ) (liftQ h) r :=
  TraceCorrelations.cast_table fast S ξ h r

/-- The rational program uses positive exterior padding. -/
theorem Results.padded_binary  (S : Finset ℕ) (a : ℕ → Bool) : Binary (liftQ (padded S a)) :=
  TraceCorrelations.padded_binary S a

/-- Both executable answers, read as real numbers, are the selected signs.
It suffices that the oracle is correct at primes up to the explicit bound. -/
theorem Results.execute_correct  (fast : Bool) (S : Finset ℕ) (a b : ℕ → Bool)
    {p : ℕ} (hp : Nat.Prime p) {h : ℕ → ℝ} (hh : Source h)
    (hb : ∀ q ≤ query fast p, Nat.Prime q → h q = if b q then -1 else 1) :
    ((execute fast S a b p).1 : ℝ) = F fast S (liftQ (padded S a)) h p ∧
    ((execute fast S a b p).2 : ℝ) = G fast S (liftQ (padded S a)) h p :=
  TraceCorrelations.execute_correct fast S a b hp hh hb

/-- First query in the delayed schedule. -/
theorem Results.first_use  : query true 2 = 11 :=
  TraceCorrelations.first_use

/-- The next batch on the delayed schedule runs up to k = 7. -/
theorem Results.second_use  : query true 3 = 17426 :=
  TraceCorrelations.second_use

/-- Exact evaluation of a uniform average over all free signs, starting
with an arbitrary prefix. It stabilizes at the displayed explicit cutoff. -/
theorem Results.conditional_energy  {H k p r : ℕ} (hr : (2^k+H+2)^2 < p+r)
    (S : Finset ℕ) (h a : ℕ → ℝ) :
    fair S h H k r p a = energy (fixed S p) h a H k :=
  TraceCorrelations.conditional_energy hr S h a

/-- Lemma 7.1, with explicit finite expectation rather than an unspecified
probability model. The rational computation also gives the exact value. -/
theorem Results.uniform_normalization  {H k r : ℕ} (hr : (2^k+H+2)^2 < r)
    (S : Finset ℕ) (h : ℕ → ℚ) {a : ℕ → ℚ} (ha : Binary (liftQ a)) :
    fair S (liftQ h) H k r 0 (liftQ a) = (qEnergy S h a H k:ℝ) ∧
    fair S (liftQ h) H k r 0 (liftQ a) ≤ workFactor H k * mult H (2^k) S :=
  TraceCorrelations.uniform_normalization hr S h ha

/-- Total variation is at most one. -/
theorem Results.error_le_one  (H : ℕ) {N : ℕ} (hN : 0<N) (f g h : ℕ → ℝ) :
    errorTV H N f g h ≤ 1 :=
  TraceCorrelations.error_le_one H hN f g h

/-- The slow calendar attains a sharper squared bound with the unchanged
prescription S. No pilot parameter or uncomputed tail is used. -/
theorem Results.finite_uniform  {H N : ℕ} (hH : 0<H) (hN : 0<N) (S : Finset ℕ)
    {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    (errorTV H N (F false S ξ h) (G false S ξ h) h)^2 ≤
    min 1 (2^(9*H+2)*(Nat.clog 2 N+1:ℝ)^4*mult H (2^(Nat.clog 2 N)) S/(2:ℝ)^(Nat.clog 2 N)) :=
  TraceCorrelations.finite_uniform hH hN S hξ hh

end
end TraceCorrelations
end
