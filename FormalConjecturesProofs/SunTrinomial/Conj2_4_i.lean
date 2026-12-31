module

public import FormalConjecturesProofs.SunTrinomial.Defs

/-! Formal Lean 4 proof of Conjecture 2.4(i) from Zhi-Wei Sun, `arXiv:2603.29973v3`. -/

@[expose] public section

namespace SunTrinomialProofs.Conj2_4_i

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false




section
open Polynomial Arxiv.«2603.29973»
namespace Sun24

theorem recT (n : ℕ) (b c : ℤ) :
    ((n:ℤ)+2)*T (n+2) b c =
    (2*n+3)*b*T (n+1) b c - (n+1)*(b^2-4*c)*T n b c := by
  let P : ℤ[X] := X^2 + C b * X + C c
  have der : derivative P = C 2 * X + C b := by
    simp [P, derivative_pow]
  have eq1 : derivative (P^(n+2)) = C ((n:ℤ)+2) *
      ((C 2 * X + C b) * P^(n+1)) := by
    rw [derivative_pow, der]
    simp
    ring
  have eq2 : derivative (derivative (P^(n+2))) = C ((n:ℤ)+2) *
      (C 2 * P^(n+1) + C ((n:ℤ)+1) *
        (C 4 * P^(n+1) + C (b^2 - 4*c) * P^n)) := by
    rw [eq1]
    simp only [derivative_C_mul, derivative_mul, derivative_add, derivative_X,
      derivative_C, derivative_pow, der, Nat.add_sub_cancel, map_add,
      map_one, map_sub, map_pow, map_mul, Nat.cast_add, Nat.cast_one]
    simp only [pow_succ P n, map_ofNat]
    unfold P
    ring
  have e1 := congrArg (fun q : ℤ[X] => q.coeff (n+1)) eq1
  have e2 := congrArg (fun q : ℤ[X] => q.coeff n) eq2
  simp only [coeff_derivative, coeff_C_mul, add_mul, coeff_add, mul_assoc,
    coeff_X_mul, Nat.cast_add, Nat.cast_one] at e1 e2
  change ((n:ℤ)+2)*(P^(n+2)).coeff (n+2) =
    (2*n+3)*b*(P^(n+1)).coeff (n+1) - (n+1)*(b^2-4*c)*(P^n).coeff n
  apply mul_left_cancel₀ (show (n:ℤ)+2 ≠ 0 by omega)
  linear_combination (2*(n:ℤ)+3)*e1 - e2
end Sun24

namespace Sun24
@[simp] theorem tZero (b c : ℤ) : T 0 b c = 1 := by simp [T]
@[simp] theorem tOne (b c : ℤ) : T 1 b c = b := by
  simp only [T, pow_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
end Sun24
end
open Arxiv.«2603.29973» Finset
namespace Sun24

noncomputable def S (n : ℕ) : ℤ :=
  ∑ k ∈ range n, (-1 : ℤ) ^ k * (16 * k + 3) * 202 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 19 (-20) * T (2 * k) 9 (-5))

theorem stepS (n : ℕ) :
    S (n+1) = 40804 * S n +
      (16 * n + 3) * ((-1:ℤ)^n * ((n.centralBinom:ℤ) * T n 19 (-20) * T (2*n) 9 (-5))) := by
  unfold S
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have h : 2 * (n + 1 - 1 - k) = 2 * (n - 1 - k) + 2 := by
      have := mem_range.mp hk
      omega
    rw [h, pow_add]
    ring
  · simp
    ring

def nextT (b c : ℤ) (n : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.2, ((2*n+3)*b*v.2 - (n+1)*(b^2-4*c)*v.1) / (n+2))

theorem nextT_eq (b c : ℤ) (n : ℕ) :
    nextT b c n (T n b c, T (n+1) b c) =
      (T (n+1) b c, T (n+2) b c) := by
  unfold nextT
  dsimp
  rw [← recT, Int.mul_ediv_cancel_left _ (by omega)]

def nextB (n : ℕ) (v : ℤ) : ℤ := 2*(2*n+1)*v / (n+1)
theorem nextB_eq (n : ℕ) :
    nextB n n.centralBinom = (n+1).centralBinom := by
  have h : ((n:ℤ)+1)*↑(n+1).centralBinom = 2*(2*n+1)*↑n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold nextB
  rw [← h, Int.mul_ediv_cancel_left _ (by omega)]

abbrev State := ℤ × ℤ × (ℤ × ℤ) × (ℤ × ℤ)

noncomputable def run : ℕ → State :=
  Nat.rec (motive := fun _ => State)
    (0, 1, (1,19), (1,9))
    (fun n v =>
    (40804*v.1 + (16*n+3)*((-1:ℤ)^n * (v.2.1*v.2.2.1.1*v.2.2.2.1)),
      nextB n v.2.1, nextT 19 (-20) n v.2.2.1,
      nextT 9 (-5) (2*n+1) (nextT 9 (-5) (2*n) v.2.2.2)))

theorem run_eq (n : ℕ) :
    run n = (S n, (n.centralBinom : ℤ), (T n 19 (-20), T (n+1) 19 (-20)),
      (T (2*n) 9 (-5), T (2*n+1) 9 (-5))) := by
  induction n with
  | zero => simp [run, S]
  | succ n ih =>
    simp only [run] at ih ⊢
    rw [ih]
    dsimp only
    rw [stepS, nextB_eq, nextT_eq, nextT_eq, nextT_eq, Nat.mul_succ]

end Sun24
namespace Sun24

theorem energy (b c : ℤ) (hc : c < 0) (n : ℕ) :
    (T (n+1) b c - b*T n b c)^2 + (4*(-c))*(T n b c)^2 ≤
      (4*(-c))*(b^2+(4*(-c)))^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x := T n b c
    let y := T (n+1) b c
    let z := T (n+2) b c
    have e : ((n:ℤ)+2)*(z-b*y) = (n+1)*(b*y-(b^2+(4*(-c)))*x) := by
      unfold x y z
      linear_combination recT n b c
    have f : (z-b*y)^2 ≤ (b*y-(b^2+(4*(-c)))*x)^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < ((n:ℤ)+2)^2 by positivity)
      rw [← mul_pow, e, mul_pow]
      gcongr <;> omega
    have hc0 : 0 < -c := by omega
    rw [pow_succ (b^2+(4*(-c))), ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    change (z-b*y)^2 + (4*(-c))*y^2 ≤ ((y-b*x)^2 + (4*(-c))*x^2)*(b^2+(4*(-c)))
    linear_combination f

theorem boundT (b c : ℤ) (hc : c < 0) (n : ℕ) :
    (T n b c)^2 ≤ (b^2+(4*(-c)))^n := by
  have hc' : 0 < 4*(-c) := by omega
  apply le_of_mul_le_mul_left _ hc'
  linarith [energy b c hc n, sq_nonneg (T (n+1) b c - b*T n b c)]

theorem boundProd (n : ℕ) :
    |(-1:ℤ)^n * ((n.centralBinom:ℤ) * T n 19 (-20) * T (2*n) 9 (-5))| ≤ 8484^n := by
  have h1 : |T n 19 (-20)| ≤ (21:ℤ)^n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, ← pow_mul, mul_comm, pow_mul]
    exact boundT 19 (-20) (by decide) n
  have h2 : |T (2*n) 9 (-5)| ≤ (101:ℤ)^n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, ← pow_mul, mul_comm n 2]
    exact boundT 9 (-5) (by decide) (2*n)
  have h3 : |(n.centralBinom:ℤ)| ≤ (4:ℤ)^n := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.centralBinom_le_four_pow n
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_mul,
      show (8484:ℤ) = 4*21*101 by rfl, mul_pow, mul_pow]
  gcongr

end Sun24
open Arxiv.«2603.29973» Finset
namespace Sun24

theorem run_S (n : ℕ) : (run n).1 = S n := by rw [run_eq]
theorem lower (n : ℕ) (hn : 3 ≤ n) : 6 * (n:ℤ) * 8484^(n-1) ≤ S n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← run_S]
    decide +kernel
  | succ n hn ih =>
    rw [stepS]
    have h := (abs_le.mp (boundProd n)).1
    have hu := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 16 * n + 3 by positivity)
    have hv := mul_le_mul_of_nonneg_left ih (show (0:ℤ) ≤ 40804 by decide)
    apply le_trans _ (add_le_add hv hu)
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        show (8484:ℤ)^n = 8484^(n-1)*8484 by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    have ha : (6 * ((n:ℤ)+1) + (16*n+3))*8484 ≤ 40804 * (6*n) := by omega
    linear_combination (8484:ℤ)^(n-1)*ha

theorem positive (n : ℕ) (hn : 0 < n) :
    0 < ∑ k ∈ range n, (-1 : ℤ) ^ k * (16 * k + 3) * 202 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 19 (-20) * T (2 * k) 9 (-5)) := by
  change 0 < S n
  by_cases h : 3 ≤ n
  · exact lt_of_lt_of_le (by positivity) (lower n h)
  · rw [← run_S]
    interval_cases n <;> decide +kernel

end Sun24

                                       

namespace Sun24
variable {R : Type*} [CommRing R]

def A (x : R) := 1+152*x+7056*x^2
def B (v : R) := 1-18*v+101*v^2
def e (x : R) := 76*x+7056*x^2
def g (v : R) := -9*v+101*v^2
def cu (x v : R) := (1-(202*v)^2*x)*(A x-2*e x)-(202*v)^2*x*A x
def cv (x v : R) := (g v-B v)*A x+2*e x*B v
def op (x v U Ux V Vx Vv : R) :=
  cu x v * U + 2*(1-(202*v)^2*x)*A x * Ux + cv x v * V + B v*A x*(Vv-2*Vx)

structure Euler (R : Type*) [CommRing R] extends R →+ R where
  prod : ∀ x y, toFun (x*y) = toFun x * y + x * toFun y

instance : CoeFun (Euler R) (fun _ => R → R) := ⟨fun D => D.toAddMonoidHom⟩

namespace Euler
variable (D : Euler R)
theorem mul (x y : R) : D (x*y) = D x * y + x * D y := D.prod x y
theorem add (x y : R) : D (x+y) = D x + D y := map_add D.toAddMonoidHom x y
theorem sub (x y : R) : D (x-y) = D x - D y := map_sub D.toAddMonoidHom x y
theorem neg (x : R) : D (-x) = -D x := map_neg D.toAddMonoidHom x
theorem one : D 1 = 0 := by simpa using D.mul 1 1
theorem num (n : ℕ) [n.AtLeastTwo] : D (ofNat(n) : R) = 0 := by
  change D.toAddMonoidHom (ofNat(n) : R) = _
  rw [← Nat.cast_ofNat, ← nsmul_one, map_nsmul, show D.toAddMonoidHom 1 = 0 from D.one, smul_zero]
theorem pow (x : R) (n : ℕ) : D (x^n) = n*x^(n-1)*D x := by
  induction n with
  | zero => simp [one]
  | succ n ih =>
    rw [pow_succ, mul, ih]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]; ring
theorem inv {x y : R} (h : x*y=1) : D y = -D x * y^2 := by
  have t := D.mul x y
  rw [h, D.one] at t
  linear_combination -y*t - D y*h
end Euler

end Sun24
open PowerSeries Arxiv.«2603.29973»
namespace Sun24
noncomputable section
variable {R : Type*} [CommRing R]

def rd (R : Type*) [CommRing R] : Euler R⟦X⟧ where
  toFun f := mk fun n => n * coeff n f
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [mul_add]
  prod f g := by
    ext n
    simp only [coeff_mk, coeff_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have he : ij.1+ij.2=n := by simpa using hij
    rw [← he, Nat.cast_add]
    ring

def liftEu (D : Euler R) : Euler R⟦X⟧ where
  toFun f := mk fun n => D (coeff n f)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp
  prod f g := by
    ext n
    simp only [coeff_mk, coeff_mul, map_add, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => D.mul _ _

theorem rd_cf (n : ℕ) (f : R⟦X⟧) : coeff n (rd R f) = n * coeff n f := coeff_mk n (fun k => k * coeff k f)
theorem lift_cf (D : Euler R) (n : ℕ) (f : R⟦X⟧) :
    coeff n (liftEu D f) = D (coeff n f) := coeff_mk n (fun k => D (coeff k f))
theorem rd_X : rd R X = X := by ext n; simp [rd_cf, coeff_X]; split <;> simp_all
theorem rd_C (v : R) : rd R (C v) = 0 := by ext n; simp [rd_cf, coeff_C]; rintro rfl; simp
theorem lift_X (D : Euler R) : liftEu D X = 0 := by
  ext n
  rw [lift_cf, coeff_X]
  split <;> simp [D.one]
theorem lift_C (D : Euler R) (v : R) : liftEu D (C v) = C (D v) := by
  ext n
  rw [lift_cf, coeff_C, coeff_C]
  split <;> simp
end
end Sun24
open PowerSeries Arxiv.«2603.29973»
namespace Sun24
noncomputable section
variable {R : Type*} [CommRing R]

def F (R : Type*) [CommRing R] : R⟦X⟧ := mk fun n => (-4:R)^n * (T n 19 (-20) : R)
def G (R : Type*) [CommRing R] : R⟦X⟧ := mk fun n => (T n 9 (-5) : R)

theorem cf_F (n : ℕ) : coeff n (F R) = (-4:R)^n*(T n 19 (-20):R) := coeff_mk _ _
theorem cf_G (n : ℕ) : coeff n (G R) = (T n 9 (-5):R) := coeff_mk _ _

theorem recCast (n : ℕ) (b c : ℤ) :
    ((n:R)+2)*(T (n+2) b c:R) =
    (2*n+3)*(b:R)*(T (n+1) b c:R) - (n+1)*((b:R)^2-4*c)*(T n b c:R) := by
  have h := congrArg (Int.cast (R:=R)) (recT n b c)
  push_cast at h
  exact h

theorem solveTR (Y : R⟦X⟧) (b d : R) (h : coeff 1 Y = b * coeff 0 Y)
    (hr : ∀ n : ℕ, ((n:R)+2)*coeff (n+2) Y =
      (2*n+3)*b*coeff (n+1) Y - (n+1)*d*coeff n Y) :
    rd R Y - C (2*b)*(X*rd R Y) + C d*(X*(X*rd R Y)) =
    C b*(X*Y) - C d*(X*(X*Y)) := by
  ext n
  match n with
  | 0 =>
    have z := rd_cf 0 Y
    simp at z
    simp [z]
  | 1 =>
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, rd_cf]
    simp [h]
  | n+2 =>
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, rd_cf, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    linear_combination hr n

theorem rd_F : A X * rd R (F R) = -e X * F R := by
  have t := solveTR (F R) (-76) 7056 (by norm_num [cf_F]) (by
    intro n
    have h := recCast (R:=R) n 19 (-20)
    norm_num at h
    simp only [cf_F, pow_succ]
    linear_combination 16*(-4:R)^n*h)
  simp only [map_mul, map_neg, map_ofNat] at t
  unfold A e
  linear_combination t

theorem rd_G : rd R (B X * G R) = g X * G R := by
  have t := solveTR (G R) 9 101 (by simp [cf_G]) (by
    intro n
    have h := recCast (R:=R) n 9 (-5)
    norm_num at h
    simp only [cf_G]
    linear_combination h)
  simp only [map_mul, map_ofNat] at t
  simp only [B, g, Euler.mul, Euler.add, Euler.sub, Euler.pow, Euler.num, Euler.one, rd_X]
  norm_num
  linear_combination t
end
end Sun24
namespace Sun24
noncomputable section
open HahnSeries
variable {R : Type*} [CommRing R]
def ldAux (f : LaurentSeries R) : LaurentSeries R where
  coeff i := i * f.coeff i
  isPWO_support' := f.isPWO_support.mono (by
    intro i h
    change (i:R) * f.coeff i ≠ 0 at h
    exact right_ne_zero_of_mul h)

theorem ldAux_sub (f : LaurentSeries R) : (ldAux f).support ⊆ f.support :=
  fun _ h => right_ne_zero_of_mul h

def ld (R : Type*) [CommRing R] : Euler (LaurentSeries R) where
  toFun := ldAux
  map_zero' := by ext; simp [ldAux]
  map_add' f g := by ext; simp [ldAux, mul_add]
  prod f g := by
    ext i
    rw [coeff_add, coeff_mul_left' f.isPWO_support (ldAux_sub f),
      coeff_mul_right' g.isPWO_support (ldAux_sub g)]
    simp only [ldAux, HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have he := (Finset.mem_antidiagonal.mp hij).2.2
    rw [← he, Int.cast_add]
    ring

theorem ld_cf (i : ℤ) (f : LaurentSeries R) :
    (ld R f).coeff i = i * f.coeff i := rfl

def hp (R : Type*) [CommRing R] := ofPowerSeries ℤ R
def vX (R : Type*) [CommRing R] := hp R PowerSeries.X
theorem hp_cf (f : PowerSeries R) (i : ℕ) :
    (hp R f).coeff i = PowerSeries.coeff i f := ofPowerSeries_apply_coeff _ _
theorem hp_all (f : PowerSeries R) (i : ℤ) :
    (hp R f).coeff i = if i < 0 then 0 else PowerSeries.coeff i.natAbs f :=
  PowerSeries.coeff_coe _ _
theorem vx_single : vX R = single 1 1 := ofPowerSeries_X
theorem vd (f : PowerSeries R) : ld R (hp R f) = hp R (rd R f) := by
  ext i
  rw [ld_cf, hp_all, hp_all, rd_cf]
  split
  · simp
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (by omega)]
theorem vd_X : ld R (vX R) = vX R := by unfold vX; rw [vd, rd_X]

def hmap {S : Type*} [CommRing S] (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := by ext; simp
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
theorem hmap_cf {S : Type*} [CommRing S] (f : R →+* S) (x : LaurentSeries R) (i : ℤ) :
    (hmap f x).coeff i = f (x.coeff i) := rfl
theorem hmap_hp {S : Type*} [CommRing S] (f : R →+* S) (x : PowerSeries R) :
    hmap f (hp R x) = hp S (PowerSeries.map f x) := by
  ext i
  rw [hmap_cf, hp_all, hp_all, PowerSeries.coeff_map]
  split <;> simp
end
end Sun24
namespace Sun24
noncomputable section
open PowerSeries Arxiv.«2603.29973»
variable {R : Type*} [CommRing R]
abbrev P (R : Type*) [CommRing R] := PowerSeries (LaurentSeries R)
def vp (R : Type*) [CommRing R] : P R := C (vX R)
def gp (R : Type*) [CommRing R] : P R := C (hp R (G R))
def diag (n : ℕ) : P R →+ R where
  toFun f := (coeff n f).coeff (2*(n:ℤ)+1)
  map_zero' := by simp
  map_add' _ _ := by simp

theorem diag_val (n : ℕ) (f : P R) : diag n f = (coeff n f).coeff (2*(n:ℤ)+1) := rfl
theorem hn_mul (n : ℕ) (f : LaurentSeries R) (i : ℤ) :
    ((n:LaurentSeries R)*f).coeff i = n*f.coeff i := by
  rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul]
  simp [nsmul_eq_mul]
theorem hi_mul (n : ℤ) (f : LaurentSeries R) (i : ℤ) :
    ((n:LaurentSeries R)*f).coeff i = n*f.coeff i := by
  rw [← map_intCast (HahnSeries.C : R →+* LaurentSeries R) n, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
theorem diag_num (n : ℕ) (f : P R) (k : ℕ) [k.AtLeastTwo] :
    diag n (ofNat(k) * f) = ofNat(k) * diag n f := by
  rw [← Nat.cast_ofNat, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
theorem diag_D (n : ℕ) (f : P R) : diag n (rd _ f) = n * diag n f := by
  rw [diag_val, rd_cf, hn_mul, diag_val]
theorem diag_E (n : ℕ) (f : P R) : diag n (liftEu (ld R) f) = (2*n+1) * diag n f := by
  rw [diag_val, lift_cf, ld_cf, diag_val]
  push_cast
  rfl
theorem diag_shift (n : ℕ) (f : P R) :
    diag (n+1) (vp R * (vp R * (X*f))) = diag n f := by
  rw [diag_val, diag_val, vp, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul,
    vx_single, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul]
  congr 1
  omega
theorem diag_z (f : P R) : diag 0 (vp R * (vp R * (X*f))) = 0 := by
  rw [diag_val, vp]
  simp

theorem diag_src (n : ℕ) :
    diag n (vp R * (F (LaurentSeries R)*gp R)) =
    (-4:R)^n*(T n 19 (-20):R)*(T (2*n) 9 (-5):R) := by
  rw [vp, gp, diag_val, coeff_C_mul, coeff_mul_C, cf_F, vx_single,
      HahnSeries.coeff_single_mul, add_sub_cancel_right, one_mul,
      show 2*(n:ℤ) = ↑(2*n:ℕ) by push_cast; rfl]
  rw [show (-4:LaurentSeries R)^n * (T n 19 (-20):LaurentSeries R) =
      ↑((-4:ℤ)^n * T n 19 (-20)) by push_cast; rfl, hi_mul, hp_cf, cf_G]
  push_cast
  rfl

theorem diag_src_full (n : ℕ) :
    diag n (vp R * ((3*F (LaurentSeries R)+16*rd _ (F _))*gp R)) =
    (16*n+3)*((-4:R)^n*(T n 19 (-20):R)*(T (2*n) 9 (-5):R)) := by
  let Y := F (LaurentSeries R)
  have hd : rd _ (vp R * (Y*gp R)) = vp R*(rd _ Y * gp R) := by
    simp only [Euler.mul, vp, gp, rd_C, zero_mul, mul_zero, zero_add, add_zero]
  change diag n (vp R * ((3*Y+16*rd _ Y)*gp R)) = _
  rw [show vp R * ((3*Y+16*rd _ Y)*gp R) =
      3*(vp R * (Y*gp R)) + 16*rd _ (vp R*(Y*gp R)) by rw [hd]; ring,
      map_add, diag_num, diag_num, diag_D]
  unfold Y
  rw [diag_src]
  ring
end
end Sun24
namespace Sun24
noncomputable section
open PowerSeries Arxiv.«2603.29973»
variable {R : Type*} [CommRing R]

def equation (Y Z : P R) : Prop :=
    (1-(202*vp R)^2*X)*(Y+2*rd _ Y) - (202*vp R)^2*X*Y +
      (liftEu (ld R) Z-2*rd _ Z-Z) =
      1200*vp R*((3*F _+16*rd _ (F _))*gp R)

theorem diag_rec (Y Z : P R) (h : equation Y Z) (n : ℕ) :
    (2*n+1)*diag n Y -
      40804*diag n (vp R*(vp R*(X*(2*Y+2*rd _ Y)))) =
      1200*((16*n+3)*((-4:R)^n*(T n 19 (-20):R)*(T (2*n) 9 (-5):R))) := by
  have e1 : (Y+2*rd _ Y)-40804*(vp R*(vp R*(X*(2*Y+2*rd _ Y))))+
      (liftEu (ld R) Z-2*rd _ Z-Z) =
      1200*(vp R*((3*F _+16*rd _ (F _))*gp R)) := by
    unfold equation at h
    linear_combination h
  have e2 := congrArg (diag n) e1
  rw [map_add, map_sub, map_add, diag_num, diag_D, diag_num, map_sub, map_sub,
      diag_E, diag_num, diag_D, diag_num, diag_src_full] at e2
  linear_combination e2

theorem transfer (Y Z : P R) (h : equation Y Z) (n : ℕ) :
    ((2*(n:R)+1)*(n.centralBinom:R))*diag n Y = 1200*4^n*(S (n+1):R) := by
  have t (k : ℕ) : ((k:R)+1)*↑(k+1).centralBinom = 2*(2*k+1)*↑k.centralBinom := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (Nat.cast (R:=R)) (Nat.succ_mul_centralBinom_succ k)
  induction n with
  | zero =>
    have q := diag_rec Y Z h 0
    rw [stepS, show S 0 = 0 by simp [S]]
    rw [diag_z] at q
    simp only [Nat.centralBinom_zero, Nat.cast_one, Nat.cast_zero, Int.cast_zero,
      pow_zero, Nat.mul_zero, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_natCast] at *
    linear_combination q
  | succ n ih =>
    have q := diag_rec Y Z h (n+1)
    rw [stepS]
    rw [diag_shift, map_add, diag_num, diag_num, diag_D] at q
    push_cast at ih q ⊢
    rw [pow_succ (-4:R), show (-4:R)^n = 4^n*(-1)^n by rw [← mul_pow, mul_neg_one]] at q
    simp only [pow_succ] at q ⊢
    linear_combination ((n+1).centralBinom:R)*q + 163216*ih +
      81608*diag n Y*t n
end
end Sun24

                                       

namespace Sun24
variable {R : Type*} [CommRing R]
def j (v : R) := -3 - 1010*v + 10201*v^2
def ej (v : R) := - 1010*v + 20402*v^2
def f0 (v : R) := 41148 + 27368388*v - 725704392*v^2 + 9841679976*v^3 - 85988921460*v^4 + 388353416532*v^5
def z0 (v : R) := -13716 - 31512*v + 4529244*v^2
def p1 (v : R) := 4 + 808*v
def l1 (_ : R) : R := -256
def m1 (v : R) := -256 - 25856*v
def f1 (x v : R) := x*((54016*v - 723968*v^2 + 2611456*v^3) + x*(4064256*v - 59158528*v^2 + 198470656*v^3))
def p2 (v : R) := 105 - 1010*v + 10201*v^2
def l2 (v : R) := -12600 + 60600*v
def m2 (v : R) := -12600 + 121200*v - 6120600*v^2
def f2 (x v : R) := x*((52800*v + 4848000*v^2 - 48964800*v^3) + x*(11692800*v + 213312000*v^2 - 3721324800*v^3))
def p3 (v : R) := -571725 + 29297070*v - 825332307*v^2 + 15846029380*v^3 - 210097949619*v^4 + 1576515075150*v^5 - 5307600753005*v^6
def l3 (v : R) := 22222306260 + 14043522107340*v - 1019869714465200*v^2 + 39051469905117552*v^3 - 957915441751743912*v^4 + 16408017864804466600*v^5 - 198593860463097724400*v^6 + 1667410630845272520240*v^7 - 8837626717313012928140*v^8 + 23514233362713759371500*v^9
def m3 (v : R) := -7407435420 + 496289827872*v - 19557715785552*v^2 + 519007913974368*v^3 - 9619560746557288*v^4 + 125312348677443040*v^5 - 1062624131557625040*v^6 + 5163403855747360160*v^7 - 9312567668401488860*v^8
def f3 (x v : R) := x*((2138431968*v - 60452058432*v^2 + 2400352752032*v^3 - 62248115879808*v^4 + 1030231269228320*v^5 - 9110995922306880*v^6 + 36516293180674400*v^7) + x*(198483965568*v - 5702384293632*v^2 + 181016413997952*v^3 - 4446864309529088*v^4 + 76052402548704640*v^5 - 687807882642722560*v^6 + 2775238281731254400*v^7))
theorem pole (D E : Euler R) (x v p l m z f : R)
    (dx : D x = x) (ex : E x = 0) (dp : D p = 0)
    (dm : D m = 0) (dl : D (B v * l) = 0)
    (hz : (1+p*x)*z = 1)
    (h1 : -2*(202*v)^2*l - m*E p = (2*l-2*m)*p)
    (h2 : x*(cu x v * B v*l + cv x v*m + B v*A x*(E m+2*l-2*m)) = f*(1+p*x)) :
    op x v (B v*l*(x*z)) (D (B v*l*(x*z))) (m*(x*z)) (D (m*(x*z))) (E (m*(x*z))) = f := by
  have t1 : D (x*z) = x*z^2 := by
    rw [D.mul, D.inv hz, D.add, D.one, D.mul, dp, dx]
    linear_combination -x*z*hz
  have t2 : E (x*z) = -E p*x^2*z^2 := by
    rw [E.mul, E.inv hz, E.add, E.one, E.mul, ex]
    ring
  unfold op
  rw [D.mul, dl, D.mul m, dm, E.mul m, t1, t2]
  linear_combination z*h2 + f*hz + B v*A x*x^2*z^2*h1 + B v*A x*x*z*(2*l-2*m)*hz
end Sun24
namespace Sun24
variable {R : Type*} [CommRing R]

def flux (D E : Euler R) (x v U V : R) := op x v U (D U) V (D V) (E V)
def U (x v w a b c : R) := f0 v*w^2 + B v*l1 v*(x*a) + B v*l2 v*(x*b) +
    B v*(l3 v*w^4)*(x*c)
def V (x v w a b c : R) := (z0 v*w) + m1 v*(x*a) + m2 v*(x*b) + m3 v*w^3*(x*c)

theorem flux_add (D E : Euler R) (x v u₁ u₂ v₁ v₂ : R) :
    flux D E x v (u₁+u₂) (v₁+v₂) = flux D E x v u₁ v₁ + flux D E x v u₂ v₂ := by
  simp only [flux, op, Euler.add]
  ring

set_option maxHeartbeats 2000000

theorem fluxStep1 (D E : Euler R) (x v a : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v)
    (ha : (1+p1 v*x)*a = 1) :
    flux D E x v (B v*l1 v*(x*a)) (m1 v*(x*a)) = f1 x v := by
    apply pole D E x v (p1 v) _ _ _ _ dx ex _ _ _ ha
    all_goals
      simp only [p1, m1, l1, B, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
        Euler.pow, Euler.neg, dv, ev, f1, cu, cv, A, e, g]
      <;> norm_num <;> ring

theorem fluxStep2 (D E : Euler R) (x v b : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v)
    (hb : (1+p2 v*x)*b = 1) :
    flux D E x v (B v*l2 v*(x*b)) (m2 v*(x*b)) = f2 x v := by
    apply pole D E x v (p2 v) _ _ _ _ dx ex _ _ _ hb
    all_goals
      simp only [p2, m2, l2, B, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
        Euler.pow, Euler.neg, dv, ev, f2, cu, cv, A, e, g]
      <;> norm_num <;> ring

theorem fluxStep3 (D E : Euler R) (x v w c : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v)
    (hc : (1+p3 v*w^2*x)*c = 1) (hw : j v*w=1) (dw : D w=0) (ew : E w= -(ej v)*w^2) :
    flux D E x v (B v*(l3 v*w^4)*(x*c)) (m3 v*w^3*(x*c)) = f3 x v*w^2 := by
    apply pole D E x v (p3 v*w^2) _ _ _ _ dx ex _ _ _ hc
    · rw [E.mul, E.pow, ew]
      have t' : -2*(202*v)^2*l3 v*j v^2 - m3 v*(E (p3 v)*j v-p3 v*2*(ej v)) =
          (2*l3 v-2*m3 v*j v)*p3 v := by
        simp only [p3, m3, l3, j, ej, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
          Euler.pow, Euler.neg, ev]
        norm_num
        ring
      norm_num
      linear_combination w^6*t' +
        (2*(202*v)^2*l3 v*w^4*(j v*w+1) + m3 v*E (p3 v)*w^5 - 2*m3 v*p3 v*w^5)*hw
    · rw [E.mul, E.pow, ew]
      have t : x*(cu x v*B v*l3 v+cv x v*m3 v*j v+
            B v*A x*(E (m3 v)*j v-3*m3 v*(ej v)+2*l3 v-2*m3 v*j v)) =
          f3 x v*(j v^2+p3 v*x) := by
        simp only [p3, m3, l3, j, ej, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
          Euler.pow, Euler.neg, ev, f3, cu, cv, A, e, g, B]
        norm_num
        ring
      norm_num
      linear_combination w^4*t +
        (f3 x v*w^2*(j v*w+1)-x*w^3*(cv x v*m3 v+B v*A x*(E (m3 v)-2*m3 v)))*hw
    all_goals
      simp only [p3, m3, l3, B, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
        Euler.pow, Euler.neg, dv, dw]
      <;> norm_num <;> ring

theorem certificate (D E : Euler R) (x v w a b c : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v)
    (hw : j v*w = 1) (ha : (1+p1 v*x)*a = 1) (hb : (1+p2 v*x)*b = 1)
    (hc : (1+p3 v*w^2*x)*c = 1) :
    flux D E x v (U x v w a b c) (V x v w a b c) = 1200*v*(3*A x-16*e x) := by
  have dw : D w = 0 := by
    rw [D.inv hw]
    simp only [j, Euler.neg, Euler.mul, Euler.num, Euler.add, Euler.sub, Euler.pow, dv]
    norm_num
  have ew : E w = -(ej v)*w^2 := by
    rw [E.inv hw]
    simp only [j, ej, Euler.neg, Euler.mul, Euler.num, Euler.add, Euler.sub, Euler.pow, ev]
    norm_num
    ring
  unfold U V
  rw [flux_add, flux_add, flux_add]
  have t1 := fluxStep1 D E x v a dx ex dv ev ha
  have t2 := fluxStep2 D E x v b dx ex dv ev hb
  have t3 := fluxStep3 D E x v w c dx ex dv ev hc hw dw ew
  rw [t1,t2,t3]
  unfold flux op
  have df : D (f0 v*w^2) = 0 := by
    simp only [f0, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.pow, dv, dw]
    norm_num
  have dz : D (z0 v*w) = 0 := by
    simp only [z0, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.pow, Euler.neg, dv, dw]
    norm_num
  rw [df, dz, E.mul, ew]
  have t : cu x v*f0 v + cv x v*z0 v*j v + B v*A x*(E (z0 v)*j v-z0 v*ej v) +
      (f1 x v+f2 x v-1200*v*(3*A x-16*e x))*j v^2 + f3 x v = 0 := by
    simp only [z0, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.pow, Euler.neg, ev]
    norm_num
    unfold cu cv A e g B f0 j ej f1 f2 f3
    ring
  linear_combination w^2*t -
    ((f1 x v+f2 x v-1200*v*(3*A x-16*e x))*(j v*w+1)+
     (cv x v*z0 v+B v*A x*E (z0 v))*w)*hw
end Sun24
namespace Sun24
variable {R : Type*} [CommRing R]

theorem differential (D E : Euler R) (x v F G U V : R)
    (df : A x * D F = -e x * F) (ef : E F = 0) (dg : D G = 0)
    (eg : E (B v*G) = g v * G) (db : D (B v) = 0) (unit : IsUnit (A x))
    (h : op x v U (D U) V (D V) (E V) = 1200*v*(3*A x-16*e x)) :
    (1-(202*v)^2*x)*(F*G*U+2*D (F*G*U)) - (202*v)^2*x*(F*G*U) +
      (E (F*(B v*G)*V)-2*D (F*(B v*G)*V)-F*(B v*G)*V) =
      1200*v*((3*F+16*D F)*G) := by
  apply unit.mul_right_cancel
  rw [D.mul, D.mul F, dg, E.mul, E.mul F, ef, eg, D.mul _ V, D.mul F, D.mul (B v), db, dg]
  unfold op cu cv at h
  linear_combination F*G*h + (2*(1-(202*v)^2*x)*G*U-2*B v*G*V-1200*v*16*G)*df

end Sun24
namespace Sun24
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

def ans (w a b c : P R) : P R := F _ * gp R * U X (vp R) w a b c

theorem deriv_gp : liftEu (ld R) (B (vp R)*gp R) = g (vp R)*gp R := by
  have h := congrArg (fun z => (C (hp R z) : P R)) (rd_G (R:=R))
  rw [← vd, ← lift_C] at h
  simp only [B, g, map_mul, map_sub, map_add, map_ofNat, map_pow, map_neg, map_one] at h
  exact h

theorem fixed_F : liftEu (ld R) (F (LaurentSeries R)) = 0 := by
  ext n
  rw [lift_cf, cf_F, Euler.mul, Euler.pow, Euler.neg, Euler.num,
    show (ld R).toAddMonoidHom (Arxiv.«2603.29973».T n 19 (-20) : LaurentSeries R) = 0 by
      rw [← zsmul_one, map_zsmul, show (ld R).toAddMonoidHom 1 = 0 from (ld R).one, smul_zero]]
  simp

theorem build (w a b c : P R)
    (hw : j (vp R)*w = 1) (ha : (1+p1 (vp R)*X)*a = 1)
    (hb : (1+p2 (vp R)*X)*b = 1) (hc : (1+p3 (vp R)*w^2*X)*c = 1) (n : ℕ) :
    ((2*(n:R)+1)*(n.centralBinom:R))*diag n (ans w a b c) = 1200*4^n*(S (n+1):R) := by
  refine transfer (ans w a b c) (F _ * (B (vp R)*gp R)*V X (vp R) w a b c) ?_ n
  have dv : rd _ (vp R) = 0 := rd_C _
  have ev : liftEu (ld R) (vp R) = vp R := by unfold vp; rw [lift_C, vd_X]
  have he := certificate (rd _) (liftEu (ld R)) X (vp R) w a b c rd_X (lift_X _) dv ev hw ha hb hc
  apply differential (rd _) (liftEu (ld R)) X (vp R) _ _ _ _ rd_F fixed_F (rd_C _) deriv_gp _ _ he
  · simp only [B, Euler.add, Euler.sub, Euler.mul, Euler.num, Euler.one, Euler.pow, dv]
    ring
  · exact isUnit_iff_constantCoeff.mpr (by simp [A])

theorem existence (n : ℕ) (hj : IsUnit (j (vX R))) :
    ∃ w a b c : P R,
      j (vp R)*w = 1 ∧ (1+p1 (vp R)*X)*a = 1 ∧
      (1+p2 (vp R)*X)*b = 1 ∧ (1+p3 (vp R)*w^2*X)*c = 1 ∧
      ((2*(n:R)+1)*(n.centralBinom:R))*diag n (ans w a b c) = 1200*4^n*(S (n+1):R) := by
  have ht : IsUnit (j (vp R)) := by
    simpa only [j, vp, map_add, map_ofNat, map_mul, map_pow, map_sub, map_neg] using hj.map C
  have ht' (p : P R) : IsUnit (1+p*X) := isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨w,hw⟩ := ht.exists_right_inv
  obtain ⟨a,ha⟩ := (ht' (p1 (vp R))).exists_right_inv
  obtain ⟨b,hb⟩ := (ht' (p2 (vp R))).exists_right_inv
  obtain ⟨c,hc⟩ := (ht' (p3 (vp R)*w^2)).exists_right_inv
  exact ⟨w,a,b,c,hw,ha,hb,hc,build w a b c hw ha hb hc n⟩
end
end Sun24

set_option maxHeartbeats 6000000

namespace Sun24
variable {R : Type*} [CommRing R]
def ns (x y z : R) := 22 +
    11*x + 5*y + 16*z +
    16*x^2 + 15*x*y + 3*x*z + 14*z^2 +
    17*x^3 + 15*x^2*y + 8*x^2*z + 15*x*y*z + 12*x*z^2 + 15*y*z^2 +
    15*x^4 + 5*x^3*y + 11*x^3*z + 20*x^2*y*z + 12*x^2*z^2 + 20*x*z^3 +
    15*x^4*z + 5*x^3*y*z + 14*x^3*z^2 + 10*x^2*y*z^2 + 20*x^2*z^3
def nl (v z : R) := 15 + 3*v + 24*v^2 + 10*v^3 + 6*v^4 + 15*v^5 + 7*v^6 + 10*v^7 + 19*v^8 + 10*v^9 + 23*v^10 + 9*v^11 + 23*v^12 + 10*v^13 +
    10*z + 5*v*z + 15*v^2*z + 6*v^3*z + 13*v^4*z + 10*v^5*z + 22*v^6*z + 11*v^7*z + 2*v^8*z + 4*v^9*z + 12*v^10*z + 22*v^11*z + 14*v^12*z + 5*v^13*z +
    5*z^2 + 19*v*z^2 + 12*v^2*z^2 + 18*v^3*z^2 + 2*v^4*z^2 + 5*v^5*z^2 + 22*v^6*z^2 + 18*v^7*z^2 + 18*v^8*z^2 + 17*v^9*z^2 + 15*v^10*z^2 + 8*v^11*z^2 + 11*v^12*z^2 +
    15*z^3 + 17*v*z^3 + 16*v^2*z^3 + 22*v^3*z^3 + 10*v^4*z^3 + 15*v^5*z^3 + 22*v^6*z^3 + 12*v^7*z^3 + 5*v^8*z^3 + 13*v^9*z^3 + v^10*z^3 + 10*v^11*z^3 + 20*v^12*z^3
def den (v z : R) := j v ^ 2 + (18+5*v+6*v^2+20*v^4)*z
def q (z : R) := 1+3*z+2*z^2
def sm (x y : R) := (1+x)^3*(1+4*x+8*y)
def la (v z : R) := (1+v)^3*j v^2*den v z^2
def fn (x : R) := (1+x)^2+10*x^2
def gn (v : R) := (1+v)^2+10*v
def pa (x v : R) := 1+p1 v*x
def pc (x v : R) := j v^2+p3 v*x
def pu (x v : R) := f0 v*pa x v*pc x v+B v*l1 v*x*j v^2*pc x v+B v*l3 v*x*pa x v
def conj25 (x v : R) := den v (v^2*x)-20*v*x

variable [CharP R 25]

theorem polynomial25 (x v : R) :
    q (v^2*x)*fn x*gn v*pu x v*conj25 x v =
    ns x (v*x) (v^2*x)*la v (v^2*x) + v^2*nl v (v^2*x)*sm x (v*x) := by
  unfold pu conj25 pa pc ns nl la sm q fn gn den B f0 l1 l3 p1 p3 j
  grind

theorem den25 (x v : R) :
    pc x v * conj25 x v = den v (v^2*x)^2 := by
  unfold pc conj25 den p3 j
  grind

theorem un25 (x v w a b c : R) (hw : j v*w = 1)
    (ha : (1+p1 v*x)*a = 1) (hc : (1+p3 v*w^2*x)*c = 1) :
    pa x v*j v^2*pc x v*U x v w a b c = pu x v := by
  have hz : l2 v = 0 := by unfold l2; grind
  have h2 : j v^2*w^2=1 := by rw [← mul_pow, hw, one_pow]
  have h3 : pc x v*w^2*c=1 := by
    unfold pc
    linear_combination hc+c*h2
  change pa x v*a=1 at ha
  unfold U pu
  rw [hz]
  linear_combination (pa x v*pc x v*f0 v+B v*l3 v*x*pa x v*pc x v*w^2*c)*h2 +
    B v*l1 v*x*j v^2*pc x v*ha + B v*l3 v*x*pa x v*h3

theorem split25 (x v w a b c F G : R) (hw : j v*w = 1)
    (ha : (1+p1 v*x)*a = 1) (hc : (1+p3 v*w^2*x)*c = 1)
    (hf : (1+x)^3*F=fn x) (hg : (1+v)^3*G=gn v) :
    q (v^2*x)*sm x (v*x)*la v (v^2*x)*(F*G*U x v w a b c) =
    ns x (v*x) (v^2*x)*la v (v^2*x) + v^2*nl v (v^2*x)*sm x (v*x) := by
  rw [← polynomial25, ← un25 x v w a b c hw ha hc, ← hf, ← hg]
  have ht : sm x (v*x) = (1+x)^3*pa x v := by unfold sm pa p1; grind
  rw [ht, la, ← den25]
  ring

end Sun24

                                       
namespace Sun24
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

theorem mapG {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f (G R) = G S := by
  ext n
  rw [coeff_map, cf_G, cf_G, map_intCast]

theorem sqG_int : B X * G ℤ * G ℤ = 1 := by
  have hb : rd ℤ (B X) = 2*g X := by
    simp only [B, g, Euler.add, Euler.sub, Euler.mul, Euler.one, Euler.num, Euler.pow, rd_X]
    norm_num
    ring
  have h := rd_G (R:=ℤ)
  rw [Euler.mul, hb] at h
  have t : rd ℤ (B X * G ℤ * G ℤ) = 0 := by
    rw [Euler.mul, rd_G]
    linear_combination G ℤ*h
  ext n
  cases n with
  | zero => simp [B, G]
  | succ n =>
    have z := congrArg (coeff (n+1)) t
    rw [rd_cf, map_zero] at z
    rw [coeff_one, if_neg (by omega)]
    exact (mul_eq_zero.mp z).resolve_left (by omega)

theorem sqG : B X * G R * G R = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) sqG_int
  simpa only [B, map_mul, map_add, map_sub, map_ofNat, map_pow, map_one, map_X, mapG] using h

theorem mapF {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f (F R) = F S := by
  ext n
  rw [coeff_map, cf_F, cf_F, map_mul, map_pow, map_neg, map_ofNat, map_intCast]

theorem psChar (R : Type*) [CommRing R] (p : ℕ) [CharP R p] : CharP R⟦X⟧ p := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff R p n]
  exact ⟨fun h => by simpa using congrArg (constantCoeff (R:=R)) h,
    fun h => by simpa using congrArg (C : R →+* R⟦X⟧) h⟩

theorem laChar (R : Type*) [CommRing R] (p : ℕ) [CharP R p] : CharP (LaurentSeries R) p := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff R p n, ← map_natCast (HahnSeries.C : R →+* LaurentSeries R) n]
  constructor
  · intro h
    have t := congrArg (fun x : LaurentSeries R => x.coeff 0) h
    simpa only [HahnSeries.C_apply,HahnSeries.coeff_single,if_true, HahnSeries.coeff_zero] using t
  · intro h
    rw [h, map_zero]

theorem pChar (R : Type*) [CommRing R] (p : ℕ) [CharP R p] : CharP (P R) p := by
  letI := laChar R p
  exact psChar _ p

theorem squareF_int : A X * F ℤ * F ℤ = 1 := by
  have ha : rd ℤ (A X) = 2*e X := by
    simp only [A, e, Euler.add, Euler.mul, Euler.one, Euler.num, Euler.pow, rd_X]
    norm_num
    ring
  have t : rd ℤ (A X * F ℤ * F ℤ) = 0 := by
    rw [Euler.mul, Euler.mul, ha]
    linear_combination 2*F ℤ * rd_F (R:=ℤ)
  ext n
  cases n with
  | zero => simp [A, F]
  | succ n =>
    have z := congrArg (coeff (n+1)) t
    rw [rd_cf, map_zero] at z
    rw [coeff_one, if_neg (by omega)]
    exact (mul_eq_zero.mp z).resolve_left (by omega)


abbrev M := ZMod 25

theorem sqF : A X * F R * F R = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) squareF_int
  simpa only [A, map_mul, map_add, map_ofNat, map_pow, map_one, map_X, mapF] using h

theorem rationalF : (1+X)^3*F M = fn X := by
  letI := psChar M 25
  have h : A (X:M⟦X⟧)*(fn X)^2=(1+X)^6 := by unfold A fn; grind
  have hu : IsUnit (A (X:M⟦X⟧)) := isUnit_iff_constantCoeff.mpr (by simp [A])
  have hv : IsUnit ((1+X)^3*F M+fn X) := by
    rw [isUnit_iff_constantCoeff]
    have hz : constantCoeff (F M) = 1 := by rw [← coeff_zero_eq_constantCoeff,cf_F]; simp
    simp only [map_add, map_pow, map_mul, map_one, constantCoeff_X, hz, fn, map_ofNat]
    norm_num
    exact isUnit_iff_exists_inv.mpr ⟨13, by decide⟩
  apply hv.mul_left_cancel
  apply hu.mul_right_cancel
  linear_combination (1+X)^6 * sqF (R:=M) - h

theorem rationalG : (1+X)^3*G M = gn X := by
  letI := psChar M 25
  have h : B (X:M⟦X⟧)*(gn X)^2=(1+X)^6 := by unfold B gn; grind
  have hu : IsUnit (B (X:M⟦X⟧)) := isUnit_iff_constantCoeff.mpr (by simp [B])
  have hv : IsUnit ((1+X)^3*G M+gn X) := by
    rw [isUnit_iff_constantCoeff]
    have hz : constantCoeff (G M) = 1 := by rw [← coeff_zero_eq_constantCoeff,cf_G]; simp
    simp only [map_add, map_pow, map_mul, map_one, constantCoeff_X, hz, gn, map_ofNat]
    norm_num
    exact isUnit_iff_exists_inv.mpr ⟨13, by decide⟩
  apply hv.mul_left_cancel
  apply hu.mul_right_cancel
  linear_combination (1+X)^6 * sqG (R:=M) - h

theorem rationalFp : (1+X)^3*F (LaurentSeries M)=fn X := by
  have h := congrArg (PowerSeries.map (HahnSeries.C : M →+* LaurentSeries M)) rationalF
  simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, fn, map_X, mapF] using h

theorem rationalGp : (1+vp M)^3*gp M=gn (vp M) := by
  have h := congrArg (fun z => (C (hp M z) : P M)) rationalG
  simp only [gn, map_mul, map_add, map_pow, map_one, map_ofNat] at h
  exact h
end
end Sun24
namespace Sun24
noncomputable section
open PowerSeries
section
variable {R S' : Type*} [CommRing R] [CommRing S'] (f : R →+* S')

def across := PowerSeries.map (hmap f)

theorem across_diag (n : ℕ) (Y : P R) : f (diag n Y) = diag n (across f Y) := by
  rw [diag_val, diag_val, across, coeff_map, hmap_cf]
theorem across_X : across f X = X := map_X _
theorem across_vp : across f (vp R) = vp S' := by
  simp only [across, vp, vX, map_C, hmap_hp, map_X]
theorem across_gp : across f (gp R) = gp S' := by
  simp only [across, gp, map_C, hmap_hp, mapG]
theorem across_F : across f (F (LaurentSeries R)) = F (LaurentSeries S') := mapF _
end
end
end Sun24

                                       
namespace Sun24
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

def cut (n : ℕ) (f : LaurentSeries R) : Prop := ∀ i : ℤ, 2*(n:ℤ) < i → f.coeff i = 0
theorem cut_mul {n m : ℕ} {f g : LaurentSeries R} (hf : cut n f) (hg : cut m g) :
    cut (n+m) (f*g) := by
  intro i hi
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have h := (Finset.mem_antidiagonal.mp hij).2.2
  by_cases h1 : 2*(n:ℤ) < ij.1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem cut_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → LaurentSeries R)
    (h : ∀ k ∈ s, cut n (f k)) : cut n (∑ k ∈ s, f k) := by
  intro i hi
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun k hk => h k hk i hi

def small (R : Type*) [CommRing R] : Subring (P R) where
  carrier := {f | ∀ n, cut n (coeff n f)}
  zero_mem' := by intro n i h; simp
  one_mem' := by
    intro n i h
    rw [coeff_one]
    split
    · rw [HahnSeries.coeff_one, if_neg (by omega)]
    · simp
  add_mem' := by
    intro f g hf hg n i hi
    rw [map_add,HahnSeries.coeff_add,hf n i hi,hg n i hi,add_zero]
  neg_mem' := by
    intro f hf n i hi
    rw [map_neg,HahnSeries.coeff_neg,hf n i hi,neg_zero]
  mul_mem' := by
    intro f g hf hg n
    rw [coeff_mul]
    refine cut_sum _ _ fun ij hij => ?_
    have h : ij.1+ij.2=n := by simpa using hij
    rw [← h]
    exact cut_mul (hf _) (hg _)

theorem small_spec {f : P R} (h : f ∈ small R) (n : ℕ) : cut n (coeff n f) := h n

theorem small_X : (X:P R) ∈ small R := by
  intro n i hi
  rw [coeff_X]
  split
  · rw [HahnSeries.coeff_one, if_neg (by omega)]
  · simp

theorem small_vX : vp R * X ∈ small R := by
  intro n i hi
  rw [vp, coeff_C_mul, coeff_X]
  split
  · rw [mul_one, vx_single, HahnSeries.coeff_single, if_neg (by omega)]
  · simp

theorem small_vvX : vp R ^ 2 * X ∈ small R := by
  intro n i hi
  rw [vp, ← map_pow, coeff_C_mul, coeff_X]
  split
  · rw [mul_one, vx_single, sq, HahnSeries.single_mul_single, HahnSeries.coeff_single, if_neg (by omega)]
  · simp

theorem small_diag {Y : P R} (h : Y ∈ small R) (n : ℕ) : diag n Y = 0 :=
  small_spec h n _ (by omega)

theorem small_div {T Y : P R} (ht : T ∈ small R)
    (ht0 : coeff 0 T = 0) (h : (1-T)*Y ∈ small R) : Y ∈ small R := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have b : cut n (coeff n (T*Y)) := by
      rw [coeff_mul]
      refine cut_sum _ _ fun ij hij => ?_
      have he : ij.1+ij.2=n := by simpa using hij
      by_cases hz : ij.1=0
      · rw [hz, ht0, zero_mul]
        intro i hi
        simp
      · have hv := cut_mul (small_spec ht ij.1) (ih ij.2 (by omega))
        rwa [he] at hv
    have a := small_spec h n
    intro i hi
    specialize a i hi
    rw [sub_mul, one_mul, map_sub, HahnSeries.coeff_sub, b i hi, sub_zero] at a
    exact a
def floorCut (n : ℕ) (f : LaurentSeries R) : Prop := ∀ i : ℤ, i < 2*(n:ℤ) → f.coeff i = 0
theorem floorCut_mul {n m : ℕ} {f g : LaurentSeries R} (hf : floorCut n f) (hg : floorCut m g) :
    floorCut (n+m) (f*g) := by
  intro i hi
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have h := (Finset.mem_antidiagonal.mp hij).2.2
  by_cases h1 : ij.1 < 2*(n:ℤ)
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem floorCut_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → LaurentSeries R)
    (h : ∀ k ∈ s, floorCut n (f k)) : floorCut n (∑ k ∈ s, f k) := by
  intro i hi
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun k hk => h k hk i hi

def large (R : Type*) [CommRing R] : Subring (P R) where
  carrier := {f | ∀ n, floorCut n (coeff n f)}
  zero_mem' := by intro n i h; simp
  one_mem' := by
    intro n i h
    rw [coeff_one]
    split
    · rw [HahnSeries.coeff_one, if_neg (by omega)]
    · simp
  add_mem' := by
    intro f g hf hg n i hi
    rw [map_add,HahnSeries.coeff_add,hf n i hi,hg n i hi,add_zero]
  neg_mem' := by
    intro f hf n i hi
    rw [map_neg,HahnSeries.coeff_neg,hf n i hi,neg_zero]
  mul_mem' := by
    intro f g hf hg n
    rw [coeff_mul]
    refine floorCut_sum _ _ fun ij hij => ?_
    have h : ij.1+ij.2=n := by simpa using hij
    rw [← h]
    exact floorCut_mul (hf _) (hg _)

theorem large_spec {f : P R} (h : f ∈ large R) (n : ℕ) : floorCut n (coeff n f) := h n

theorem large_vvX : vp R ^ 2 * X ∈ large R := by
  intro n i hi
  rw [vp, ← map_pow, coeff_C_mul, coeff_X]
  split
  · rw [mul_one, vx_single, sq, HahnSeries.single_mul_single, HahnSeries.coeff_single, if_neg (by omega)]
  · simp

theorem large_div {T Y : P R} (ht : T ∈ large R)
    (ht0 : coeff 0 T = 0) (h : (1-T)*Y ∈ large R) : Y ∈ large R := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have b : floorCut n (coeff n (T*Y)) := by
      rw [coeff_mul]
      refine floorCut_sum _ _ fun ij hij => ?_
      have he : ij.1+ij.2=n := by simpa using hij
      by_cases hz : ij.1=0
      · rw [hz, ht0, zero_mul]
        intro i hi
        simp
      · have hv := floorCut_mul (large_spec ht ij.1) (ih ij.2 (by omega))
        rwa [he] at hv
    have a := large_spec h n
    intro i hi
    specialize a i hi
    rw [sub_mul, one_mul, map_sub, HahnSeries.coeff_sub, b i hi, sub_zero] at a
    exact a

theorem large_diag {Y : P R} (h : Y ∈ large R) (n : ℕ) :
    diag n (vp R^2*Y) = 0 := by
  rw [diag_val, vp, ← map_pow, coeff_C_mul, vx_single, sq, HahnSeries.single_mul_single,
    HahnSeries.coeff_single_mul]
  rw [large_spec h n _ (by omega), mul_zero]

theorem large_hp (u : R⟦X⟧) : (C (hp R u) : P R) ∈ large R := by
  intro n i hi
  rw [coeff_C]
  split
  · subst n
    rw [hp_all, if_pos (by omega)]
  · simp

theorem small_mem (s : Subring R) (x y z : R) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    ns x y z ∈ s ∧ q z*sm x y ∈ s := by
  have mem (a : s) : s.subtype a ∈ s := a.property
  have t := And.intro (mem (ns ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩)) (mem (q ⟨z,hz⟩ * sm ⟨x,hx⟩ ⟨y,hy⟩))
  simp only [ns,q,sm,map_add,map_mul,map_pow,map_ofNat,map_one] at t
  exact t

theorem large_mem (s : Subring R) (v z : R) (hv : v ∈ s) (hz : z ∈ s) :
    nl v z ∈ s ∧ q z*la v z ∈ s := by
  have mem (a : s) : s.subtype a ∈ s := a.property
  have t := And.intro (mem (nl ⟨v,hv⟩ ⟨z,hz⟩)) (mem (q ⟨z,hz⟩ * la ⟨v,hv⟩ ⟨z,hz⟩))
  simp only [nl,q,la,den,j,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_neg] at t
  exact t

theorem small_rat (n d : P R) (hn : n ∈ small R) (hd : d ∈ small R)
    (h0 : constantCoeff d=1) : ∃ y : P R, d*y=n ∧ y ∈ small R := by
  obtain ⟨b,hb⟩ := (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff d) by rw [h0]; exact isUnit_one)).exists_right_inv
  have h : d*(b*n) = n := by rw [← mul_assoc, hb, one_mul]
  refine ⟨_, h, small_div ((small R).sub_mem (small R).one_mem hd) ?_ ?_⟩
  · rw [coeff_zero_eq_constantCoeff, map_sub, map_one, h0, sub_self]
  · rwa [sub_sub_cancel, h]

theorem large_rat (n d : P R) (hn : n ∈ large R) (hd : d ∈ large R)
    (u : R⟦X⟧) (h0 : constantCoeff d=hp R u) (hu : IsUnit u) :
    IsUnit d ∧ ∃ y : P R, d*y=n ∧ y ∈ large R := by
  have hd' : IsUnit d := isUnit_iff_constantCoeff.mpr (by rw [h0]; exact hu.map _)
  obtain ⟨b,hb⟩ := hd'.exists_right_inv
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  have h : d*(b*n) = n := by rw [← mul_assoc, hb, one_mul]
  refine ⟨hd', _, h, large_div ((large R).sub_mem (large R).one_mem
    ((large R).mul_mem hd (large_hp r))) ?_ ?_⟩
  · rw [coeff_zero_eq_constantCoeff, map_sub, map_one, map_mul, h0, constantCoeff_C,
      ← map_mul, hr, map_one, sub_self]
  · rw [sub_sub_cancel, mul_comm d, mul_assoc, h]
    exact (large R).mul_mem (large_hp r) hn

theorem diag_of_split [CharP R 25] (Y : P R) (x v : P R) (hx : x=X) (hv : v=vp R)
    (h : q (v^2*x)*sm x (v*x)*la v (v^2*x)*Y =
    ns x (v*x) (v^2*x)*la v (v^2*x) + v^2*nl v (v^2*x)*sm x (v*x))
    (n : ℕ) : diag n Y = 0 := by
  subst x v
  let z : P R := vp R ^ 2 * X
  have hs := small_mem (small R) X (vp R * X) z small_X small_vX small_vvX
  have hl := large_mem (large R) (vp R) z (large_hp X) large_vvX
  have hz : constantCoeff z = 0 := by simp [z]
  have hq : constantCoeff (q z) = 1 := by simp [q, hz]
  have hm : constantCoeff (sm X (vp R * X)) = 1 := by simp [sm]
  have ht : constantCoeff (q z*sm X (vp R * X)) = 1 := by rw [map_mul,hq,hm,mul_one]
  obtain ⟨a,ha,has⟩ := small_rat _ _ hs.1 hs.2 ht
  have hu : IsUnit ((1+X)^3*j X^2*(j X^2)^2 : R⟦X⟧) := by
    have h3 : IsUnit (3:R) := isUnit_iff_exists_inv.mpr ⟨17, by grind⟩
    rw [isUnit_iff_constantCoeff]
    simp only [j, map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat, map_one, constantCoeff_X,
      add_zero, mul_zero, one_pow, one_mul, sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact (h3.neg.pow _).mul ((h3.neg.pow _).pow _)
  have hc : constantCoeff (q z*la (vp R) z) = hp R ((1+X)^3*j X^2*(j X^2)^2) := by
    rw [map_mul,hq,one_mul]
    simp [la, den, j, hz, vp, vX, map_ofNat]
  obtain ⟨hl',b,hb,hbl⟩ := large_rat _ _ hl.1 hl.2 _ hc hu
  have hu1 : IsUnit (sm X (vp R * X)) := isUnit_iff_constantCoeff.mpr (by rw [hm]; exact isUnit_one)
  have he : Y = a+vp R^2*b := by
    apply (hl'.mul hu1).mul_right_cancel
    change q z*sm X (vp R*X)*la (vp R) z*Y =
      ns X (vp R*X) z*la (vp R) z + vp R^2*nl (vp R) z*sm X (vp R*X) at h
    linear_combination h - la (vp R) z*ha - vp R^2*sm X (vp R*X)*hb
  rw [he, map_add, small_diag has, large_diag hbl, add_zero]
end
end Sun24


namespace Sun24
noncomputable section
open PowerSeries Arxiv.«2603.29973»
variable {R : Type*} [CommRing R]

theorem v_unit : IsUnit (vX R) := by
  rw [vx_single]
  refine isUnit_iff_exists_inv.mpr ⟨HahnSeries.single (-1 : ℤ) 1, ?_⟩
  simp

theorem j_coprime_three : IsCoprime (j (vX R)) 3 := by
  have ht : IsUnit (1+(X : R⟦X⟧)) := isUnit_iff_constantCoeff.mpr (by simp)
  have hu : IsUnit (vX R*(1+vX R)) := v_unit.mul (by
    simpa only [map_add,map_one,vX] using ht.map (hp R))
  obtain ⟨z,hz⟩ := hu.exists_right_inv
  refine ⟨z,z*(1+337*vX R-3400*vX R^2),?_⟩
  unfold j
  linear_combination hz

theorem j_coprime_other (n : ℕ) (hn : ¬3 ∣ n) : IsCoprime (j (vX R)) (n:LaurentSeries R) := by
  obtain ⟨a,b,hab⟩ : ∃ a b : ℤ, a*(-3) + b*n = 1 := by
    by_cases h : n%3=1
    · exact ⟨(n:ℤ)/3,1,by omega⟩
    · exact ⟨-((n:ℤ)/3+1),-1,by omega⟩
  have hu : IsUnit ((a:R⟦X⟧)*j X + (b:R⟦X⟧)*(n:R⟦X⟧)) := by
    rw [isUnit_iff_constantCoeff]
    have he : ((a:R)*(-3)+(b:R)*(n:R)) = 1 := by
      have h := congrArg (Int.cast (R:=R)) hab
      push_cast at h
      exact h
    simp only [j, map_add, map_sub, map_neg, map_mul, map_pow, map_intCast, map_natCast, constantCoeff_X, map_ofNat, mul_zero, sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, mul_one, he]
    exact isUnit_one
  have hv := hu.map (hp R)
  simp only [j,map_add,map_mul,map_intCast,map_natCast,map_pow,map_ofNat,map_sub,map_neg] at hv
  obtain ⟨z,hz⟩ := hv.exists_right_inv
  refine ⟨z*a,z*b,?_⟩
  unfold j vX
  linear_combination hz

theorem j_coprime (n : ℕ) (hn : n ≠ 0) : IsCoprime (j (vX R)) (n:LaurentSeries R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 3 ∣ n
    · obtain ⟨k,rfl⟩ := h
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact j_coprime_three.mul_right (ih k (by omega) (by omega))
    · exact j_coprime_other n h

theorem j_unit {n : ℕ} (hn : n ≠ 0) : IsUnit (j (vX (ZMod n))) := by
  have h : (n:LaurentSeries (ZMod n)) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (HahnSeries.C : ZMod n →+* LaurentSeries (ZMod n)) (ZMod.natCast_self n)
  apply isCoprime_zero_right.mp
  rw [← h]
  exact j_coprime n hn

def TG (b c : ℤ) : ℤ⟦X⟧ := mk (fun n => T n b c)
theorem cf_TG (b c : ℤ) (n : ℕ) : coeff n (TG b c) = T n b c := coeff_mk _ _

theorem tg_sq (b c : ℤ) :
    (1-C (2*b)*X+C (b^2-4*c)*X^2)*TG b c*TG b c=1 := by
  let d := b^2-4*c
  let Y := TG b c
  let H : ℤ⟦X⟧ := 1-C (2*b)*X+C d*X^2
  have hr := solveTR Y b d (by simp [Y,cf_TG]) (by
    intro n
    simp only [Y,cf_TG]
    exact recT n b c)
  have ht : rd ℤ (H*Y*Y) = 0 := by
    unfold H
    simp only [Euler.mul,Euler.add,Euler.sub,Euler.one,Euler.pow,rd_C,rd_X]
    norm_num at hr ⊢
    linear_combination 2*Y*hr
  change H*Y*Y=1
  ext n
  cases n with
  | zero => simp [H, Y, TG]
  | succ n =>
    have z := congrArg (coeff (n+1)) ht
    rw [rd_cf, map_zero] at z
    rw [coeff_one, if_neg (by omega)]
    exact (mul_eq_zero.mp z).resolve_left (by omega)

abbrev Bit := ZMod 2
theorem T_bit (b c : ℤ) (hb : (b:Bit)=1) (n : ℕ) : (T n b c:Bit)=1 := by
  letI : CharP Bit⟦X⟧ 2 := by
    constructor
    intro k
    rw [← CharP.cast_eq_zero_iff Bit 2 k]
    exact ⟨fun h => by simpa using congrArg (constantCoeff (R:=Bit)) h,
      fun h => by simpa using congrArg (C : Bit →+* Bit⟦X⟧) h⟩
  let f := Int.castRingHom Bit
  let Y := PowerSeries.map f (TG b c)
  have hh : ((1-X)*Y)^2=1^2 := by
    have h := congrArg (PowerSeries.map f) (tg_sq b c)
    have hb' : f b = 1 := hb
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_C,map_X,hb'] at h
    unfold Y
    grind
  have hy : (1-X)*Y=1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
    · exact he
    · simpa only [CharTwo.neg_eq] using he
  have h : coeff n Y = 1 := by
    induction n with
    | zero => simp [Y,TG]
    | succ n ih =>
      rw [sub_mul,one_mul] at hy
      have t := congrArg (coeff (n+1)) hy
      rw [map_sub,coeff_succ_X_mul,coeff_one,if_neg (by omega),ih] at t
      exact sub_eq_zero.mp t
  rw [show Y = PowerSeries.map f (TG b c) from rfl,coeff_map,cf_TG] at h
  exact h

end
end Sun24


namespace Sun24
open Arxiv.«2603.29973»

def denom (n : ℕ) : ℤ := (2*(n:ℤ)+1)*n.centralBinom

theorem denom_eq (n : ℕ) :
    ((n+1 : ℕ):ℤ) * (Nat.choose (2*(n+1)-1) (n+1-1):ℤ) = denom n := by
  have h : (2*n+1).choose (n+1) = (2*n+1).choose n := by
    rw [← Nat.choose_symm (show n ≤ 2*n+1 by omega), show 2*n+1-n=n+1 by omega]
  have hb : (n+1).centralBinom = 2*(2*n+1).choose n := by
    change (2*(n+1)).choose (n+1) = _
    rw [show 2*(n+1)=2*n+1+1 by omega,
      Nat.choose_succ_succ, h, two_mul ((2*n+1).choose n)]
  have ht := Nat.succ_mul_centralBinom_succ n
  rw [hb] at ht
  have hz : (n+1)*(2*n+1).choose n = (2*n+1)*n.centralBinom := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [mul_left_comm, ht, mul_assoc]
  rw [show 2*(n+1)-1=2*n+1 by omega, Nat.add_sub_cancel]
  unfold denom
  exact_mod_cast hz

theorem cancel_power (n : ℕ) (u : ℤ)
    (h : denom n ∣ 4^(n+2)*((n.centralBinom:ℤ)*u)) :
    2*(n:ℤ)+1 ∣ u := by
  have hc : IsCoprime (2*(n:ℤ)+1) (2:ℤ) := ⟨1,-(n:ℤ),by ring⟩
  have hp : IsCoprime (2*(n:ℤ)+1) ((4:ℤ)^(n+2)) := by
    rw [show (4:ℤ) = 2^2 by decide]
    exact hc.pow_right.pow_right
  apply hp.dvd_of_dvd_mul_left
  have hb : (n.centralBinom:ℤ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos n).ne'
  apply (mul_dvd_mul_iff_left hb).mp
  unfold denom at h
  rw [mul_comm (2*(n:ℤ)+1), mul_left_comm] at h
  exact h

theorem integral_odd (hdiv : ∀ n : ℕ, denom n ∣ 4^(n+2)*(3*S (n+1))) (n : ℕ) :
    ∃ z : ℤ, 3*S (n+1) = denom n*z ∧ Odd z := by
  induction n with
  | zero =>
    refine ⟨9, ?_, by decide⟩
    rw [stepS,show S 0=0 by simp [S]]
    norm_num [denom]
  | succ n ih =>
    obtain ⟨z,hz,_⟩ := ih
    let k := n+1
    let u : ℤ := 20402*k*z + 3*(16*k+3)*((-1:ℤ)^k*T k 19 (-20)*T (2*k) 9 (-5))
    have ht : ((k:ℤ))*k.centralBinom = 2*denom n := by
      unfold k denom
      rw [← mul_assoc]
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have he : 3*S (k+1) = (k.centralBinom:ℤ)*u := by
      rw [stepS]
      unfold u
      change 3*S k = denom n*z at hz
      linear_combination 40804*hz - 20402*z*ht
    have hd := hdiv k
    rw [he] at hd
    obtain ⟨w,hw⟩ := cancel_power k u hd
    refine ⟨w, ?_, ?_⟩
    · change 3*S (k+1) = denom k*w
      rw [he,hw,denom]
      ring
    · have hb : (u:Bit) = 1 := by
        unfold u
        push_cast
        rw [T_bit 19 (-20) (by decide), T_bit 9 (-5) (by decide),
          show (-1:Bit)=1 by decide, one_pow]
        grind
      have hw' : (w:Bit)=1 := by
        rw [hw] at hb
        push_cast at hb
        grind
      have hdw : 2 ∣ w-1 := by
        have hh : ((w-1:ℤ):Bit)=0 := by simp [hw']
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (w-1) 2).mp hh
      obtain ⟨a,ha⟩ := hdw
      exact ⟨a, by omega⟩

end Sun24


namespace Sun24
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

theorem vanishing (w a b c : P M)
    (hw : j (vp M)*w = 1) (ha : (1+p1 (vp M)*X)*a=1)
    (hc : (1+p3 (vp M)*w^2*X)*c=1) (n : ℕ) :
    diag n (ans w a b c) = 0 := by
  letI := pChar M 25
  exact diag_of_split _ X (vp M) rfl rfl
    (split25 X (vp M) w a b c _ _ hw ha hc rationalFp rationalGp) n

theorem mod_zero (f : R →+* M) (w a b c : P R)
    (hw : j (vp R)*w = 1) (ha : (1+p1 (vp R)*X)*a=1)
    (hc : (1+p3 (vp R)*w^2*X)*c=1) (n : ℕ) :
    f (diag n (ans w a b c)) = 0 := by
  have ht := congrArg (across f) hw
  have hu := congrArg (across f) ha
  have hq := congrArg (across f) hc
  rw [across_diag]
  simp only [ans, U, j, p1, p3, B, f0, l1, l2, l3, map_one, map_ofNat, map_add, map_mul, map_pow,
    map_sub, map_neg, across_X, across_vp, across_gp, across_F] at ht hu hq ⊢
  exact vanishing (across f w) (across f a) (across f b) (across f c) ht hu hq n

end
theorem cancel_mod (d : ℕ) (s : ℤ) (t : ZMod (25*d))
    (h : (d:ZMod (25*d))*t = 25*(s:ZMod (25*d)))
    (h0 : ZMod.castHom (dvd_mul_right 25 d) M t = 0) :
    (d:ℤ) ∣ s := by
  let a : ℤ := ZMod.cast t
  have ha : (a : ZMod (25*d)) = t := ZMod.intCast_zmod_cast _
  rw [← ha, map_intCast] at h0
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd a 25).mp h0
  obtain ⟨z,hz⟩ := ht
  have hh : ((25*s : ℤ) : ZMod (25*d)) = 0 := by
    rw [Int.cast_mul, Int.cast_ofNat, ← h, ← ha, hz, Int.cast_mul, Int.cast_natCast]
    rw [← mul_assoc, mul_comm (d:ZMod (25*d)), ← Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  rw [Nat.cast_mul, Nat.cast_ofNat] at hd
  exact (mul_dvd_mul_iff_left (show (25:ℤ) ≠ 0 by decide)).mp hd

theorem multiplied (n : ℕ) : denom n ∣ 4^(n+2)*(3*S (n+1)) := by
  let d := (2*n+1)*n.centralBinom
  have hd : 25*d ≠ 0 := by
    have := Nat.centralBinom_pos n
    unfold d
    positivity
  obtain ⟨w,a,b,c,hw,ha,hb,hc,h⟩ := existence n (j_unit hd)
  have he : denom n = (d:ℤ) := by simp [d,denom]
  rw [he]
  apply cancel_mod d _ (diag n (ans w a b c)) _ (mod_zero _ w a b c hw ha hc n)
  rw [show (d:ZMod (25*d)) = (2*(n:ZMod (25*d))+1)*(n.centralBinom:ZMod (25*d)) by
    simp [d], h]
  push_cast
  rw [pow_add]
  ring

end Sun24

theorem sun24_proved : ∀ (n : ℕ), 0 < n → ∃ z : ℤ, 0 < z ∧
    (3 : ℤ) * (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (16 * k + 3 : ℤ) * 202 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * Arxiv.«2603.29973».T k 19 (-20) * Arxiv.«2603.29973».T (2 * k) 9 (-5))) =
    (n * Nat.choose (2 * n - 1) (n - 1) : ℤ) * z ∧
    Odd z := by
  intro n hn
  obtain _|n := n
  · omega
  obtain ⟨z,hz,ho⟩ := Sun24.integral_odd Sun24.multiplied n
  have hs : 0 < Sun24.S (n+1) := Sun24.positive _ hn
  have hp : 0 < 3*Sun24.S (n+1) := by omega
  rw [hz] at hp
  refine ⟨z, pos_of_mul_pos_right hp (by unfold Sun24.denom; positivity), ?_, ho⟩
  rw [Sun24.denom_eq]
  exact hz

end SunTrinomialProofs.Conj2_4_i
