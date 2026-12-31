module

public import FormalConjecturesProofs.SunTrinomial.Defs

/-! Formal Lean 4 proof of Conjecture 2.3(i) from Zhi-Wei Sun, `arXiv:2603.29973v3`. -/

@[expose] public section

namespace SunTrinomialProofs.Conj2_3_i

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false


section
open Polynomial Arxiv.«2603.29973»
namespace Trin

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
end Trin

namespace Trin
@[simp] theorem tZero (b c : ℤ) : T 0 b c = 1 := by simp [T]
@[simp] theorem tOne (b c : ℤ) : T 1 b c = b := by
  simp only [T, pow_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
end Trin
end
namespace Trin
variable {R : Type*} [CommRing R]

def A (x : R) := 1+16*x+100*x^2
def B (v : R) := 1-14*v+85*v^2
def e (x : R) := 8*x+100*x^2
def g (v : R) := -7*v+85*v^2
def cu (x v : R) := (4-(85*v)^2*x)*(A x-2*e x)-(85*v)^2*x*A x
def cv (x v : R) := (g v-B v)*A x+2*e x*B v
def op (x v U Ux V Vx Vv : R) :=
  cu x v * U + 2*(4-(85*v)^2*x)*A x * Ux + cv x v * V + B v*A x*(Vv-2*Vx)

def p1 (v : R) := 85*v+1
def l1 (_ : R) : R := -8
def m1 (v : R) := -16*(85*v+2)
def p2 (v : R) := 1445*v^2-153*v+18
def l2 (v : R) := 1989*v-468
def m2 (v : R) := -234*(1445*v^2-68*v+8)
def j (v : R) := 85*v+2
def p3 (v : R) := -((85*v)^4-17*(85*v)^3+166*(85*v)^2-900*(85*v)+3000)
def l3 (v : R) := 1768000+1407600*(85*v)-454240*(85*v)^2+98600*(85*v)^3-
  9180*(85*v)^4+595*(85*v)^5
def m3 (v : R) := -170*((85*v)^2-4*(85*v)+40)*((85*v)^2-8*(85*v)+52)*(85*v-10)
def f0 (v : R) := 752+59744*v-5026*85*v^2+486*85^2*v^3
def f1 (x v : R) := x*((2944*v-31280*v^2+115600*v^3)+x*(22400*v-299200*v^2+924800*v^3))
def f2 (x v : R) := x*((5148*v+179010*v^2-1690650*v^3)+x*(117000*v-13525200*v^3))
def f3 (x v : R) := x*((2074000*v-13583000*v^2+641146500*v^3-7412488750*v^4+
  62118743750*v^5)+x*(25772000*v-223108000*v^2+4554351000*v^3-51783020000*v^4+
  496949950000*v^5))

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

theorem pole (D E : Euler R) (x v p l m z f : R)
    (dx : D x = x) (ex : E x = 0) (dp : D p = 0)
    (dm : D m = 0) (dl : D (B v * l) = 0)
    (hz : (1+p*x)*z = 1)
    (h1 : -2*(85*v)^2*l - m*E p = (8*l-2*m)*p)
    (h2 : x*(cu x v * B v*l + cv x v*m + B v*A x*(E m+8*l-2*m)) = f*(1+p*x)) :
    op x v (B v*l*(x*z)) (D (B v*l*(x*z))) (m*(x*z)) (D (m*(x*z))) (E (m*(x*z))) = f := by
  have t1 : D (x*z) = x*z^2 := by
    rw [D.mul, D.inv hz, D.add, D.one, D.mul, dp, dx]
    linear_combination -x*z*hz
  have t2 : E (x*z) = -E p*x^2*z^2 := by
    rw [E.mul, E.inv hz, E.add, E.one, E.mul, ex]
    ring
  unfold op
  rw [D.mul, dl, D.mul m, dm, E.mul m, t1, t2]
  linear_combination z*h2 + f*hz + B v*A x*x^2*z^2*h1 + B v*A x*x*z*(8*l-2*m)*hz
end Trin
open PowerSeries Arxiv.«2603.29973»
namespace Trin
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
end Trin
open PowerSeries Arxiv.«2603.29973»
namespace Trin
noncomputable section
variable {R : Type*} [CommRing R]

def F (R : Type*) [CommRing R] : R⟦X⟧ := mk fun n => (-1:R)^n * (T n 8 (-9) : R)
def G (R : Type*) [CommRing R] : R⟦X⟧ := mk fun n => (T n 7 (-9) : R)

theorem cf_F (n : ℕ) : coeff n (F R) = (-1:R)^n*(T n 8 (-9):R) := coeff_mk _ _
theorem cf_G (n : ℕ) : coeff n (G R) = (T n 7 (-9):R) := coeff_mk _ _

theorem recCast (n : ℕ) (b : ℤ) :
    ((n:R)+2)*(T (n+2) b (-9):R) =
    (2*n+3)*(b:R)*(T (n+1) b (-9):R) - (n+1)*((b:R)^2+36)*(T n b (-9):R) := by
  have h := congrArg (Int.cast (R:=R)) (recT n b (-9))
  push_cast at h
  linear_combination h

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
  have t := solveTR (F R) (-8) 100 (by simp [cf_F]) (by
    intro n
    have h := recCast (R:=R) n 8
    norm_num at h
    simp only [cf_F, pow_succ]
    linear_combination (-1:R)^n*h)
  simp only [map_mul, map_neg, map_ofNat] at t
  unfold A e
  linear_combination t

theorem rd_G : rd R (B X * G R) = g X * G R := by
  have t := solveTR (G R) 7 85 (by simp [cf_G]) (by
    intro n
    have h := recCast (R:=R) n 7
    norm_num at h
    simp only [cf_G]
    linear_combination h)
  simp only [map_mul, map_ofNat] at t
  simp only [B, g, Euler.mul, Euler.add, Euler.sub, Euler.pow, Euler.num, Euler.one, rd_X]
  norm_num
  linear_combination t
end
end Trin
namespace Trin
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
end Trin
namespace Trin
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
    (-1:R)^n*(T n 8 (-9):R)*(T (2*n) 7 (-9):R) := by
  rw [vp, gp, diag_val, coeff_C_mul, coeff_mul_C, cf_F, vx_single,
      HahnSeries.coeff_single_mul, add_sub_cancel_right, one_mul,
      show 2*(n:ℤ) = ↑(2*n:ℕ) by push_cast; rfl]
  rw [show (-1:LaurentSeries R)^n * (T n 8 (-9):LaurentSeries R) =
      ↑((-1:ℤ)^n * T n 8 (-9)) by push_cast; rfl, hi_mul, hp_cf, cf_G]
  push_cast
  rfl

theorem diag_src_full (n : ℕ) :
    diag n (vp R * ((136*F (LaurentSeries R)+585*rd _ (F _))*gp R)) =
    (585*n+136)*((-1:R)^n*(T n 8 (-9):R)*(T (2*n) 7 (-9):R)) := by
  let Y := F (LaurentSeries R)
  have hd : rd _ (vp R * (Y*gp R)) = vp R*(rd _ Y * gp R) := by
    simp only [Euler.mul, vp, gp, rd_C, zero_mul, mul_zero, zero_add, add_zero]
  change diag n (vp R * ((136*Y+585*rd _ Y)*gp R)) = _
  rw [show vp R * ((136*Y+585*rd _ Y)*gp R) =
      136*(vp R * (Y*gp R)) + 585*rd _ (vp R*(Y*gp R)) by rw [hd]; ring,
      map_add, diag_num, diag_num, diag_D]
  unfold Y
  rw [diag_src]
  ring
end
end Trin
open Arxiv.«2603.29973» Finset
namespace Trin

noncomputable def S (n : ℕ) : ℤ :=
  ∑ k ∈ range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9))

theorem stepS (n : ℕ) :
    S (n+1) = 7225 * S n +
      (585 * n + 136) * ((-1:ℤ)^n * ((n.centralBinom:ℤ) * T n 8 (-9) * T (2*n) 7 (-9))) := by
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

def nextT (b : ℤ) (n : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.2, ((2*n+3)*b*v.2 - (n+1)*(b^2+36)*v.1) / (n+2))

theorem nextT_eq (b : ℤ) (n : ℕ) :
    nextT b n (T n b (-9), T (n+1) b (-9)) =
      (T (n+1) b (-9), T (n+2) b (-9)) := by
  unfold nextT
  dsimp
  rw [show (b^2 + 36 : ℤ) = b^2 - 4*(-9) by ring, ← recT, Int.mul_ediv_cancel_left _ (by omega)]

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
    (0, 1, (1,8), (1,7))
    (fun n v =>
    (7225*v.1 + (585*n+136)*((-1:ℤ)^n * (v.2.1*v.2.2.1.1*v.2.2.2.1)),
      nextB n v.2.1, nextT 8 n v.2.2.1,
      nextT 7 (2*n+1) (nextT 7 (2*n) v.2.2.2)))

theorem run_eq (n : ℕ) :
    run n = (S n, (n.centralBinom : ℤ), (T n 8 (-9), T (n+1) 8 (-9)),
      (T (2*n) 7 (-9), T (2*n+1) 7 (-9))) := by
  induction n with
  | zero => simp [run, S]
  | succ n ih =>
    simp only [run] at ih ⊢
    rw [ih]
    dsimp only
    rw [stepS, nextB_eq, nextT_eq, nextT_eq, nextT_eq, Nat.mul_succ]

end Trin
namespace Trin
noncomputable section
open PowerSeries Arxiv.«2603.29973»
variable {R : Type*} [CommRing R]

def equation (Y Z : P R) : Prop :=
    (4-(85*vp R)^2*X)*(Y+2*rd _ Y) - (85*vp R)^2*X*Y +
      (liftEu (ld R) Z-2*rd _ Z-Z) =
      8*vp R*((136*F _+585*rd _ (F _))*gp R)

theorem diag_rec (Y Z : P R) (h : equation Y Z) (n : ℕ) :
    4*(2*n+1)*diag n Y -
      7225*diag n (vp R*(vp R*(X*(2*Y+2*rd _ Y)))) =
      8*((585*n+136)*((-1:R)^n*(T n 8 (-9):R)*(T (2*n) 7 (-9):R))) := by
  have e1 : 4*(Y+2*rd _ Y)-7225*(vp R*(vp R*(X*(2*Y+2*rd _ Y))))+
      (liftEu (ld R) Z-2*rd _ Z-Z) =
      8*(vp R*((136*F _+585*rd _ (F _))*gp R)) := by
    unfold equation at h
    linear_combination h
  have e2 := congrArg (diag n) e1
  rw [map_add, map_sub, diag_num, map_add, diag_num, diag_D, diag_num, map_sub, map_sub,
      diag_E, diag_num, diag_D, diag_num, diag_src_full] at e2
  linear_combination e2

theorem transfer (Y Z : P R) (h : equation Y Z) (n : ℕ) :
    (2*((n:R)+1)*((n+1).centralBinom : R))*diag n Y = 8*(S (n+1):R) := by
  have t (k : ℕ) : ((k:R)+1)*↑(k+1).centralBinom = 2*(2*k+1)*↑k.centralBinom := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (Nat.cast (R:=R)) (Nat.succ_mul_centralBinom_succ k)
  induction n with
  | zero =>
    have q := diag_rec Y Z h 0
    rw [stepS]
    push_cast
    rw [show (Nat.centralBinom 1 : R) = 2 by rw [show Nat.centralBinom 1 = 2 by rfl, Nat.cast_ofNat]]
    rw [diag_z] at q
    have h0 : S 0 = 0 := by simp [S]
    rw [h0]
    simp only [Nat.centralBinom_zero, Nat.cast_one, Nat.cast_zero, Int.cast_zero, pow_zero, Nat.mul_zero] at *
    linear_combination q
  | succ n ih =>
    have q := diag_rec Y Z h (n+1)
    rw [stepS]
    push_cast
    rw [mul_assoc (2:R), show (n:R)+1 = ↑(n+1:ℕ) by push_cast; rfl, t]
    rw [diag_shift, map_add, diag_num, diag_num, diag_D] at q
    push_cast at ih q ⊢
    linear_combination ((n+1).centralBinom:R)*q + 7225*ih
end
end Trin
namespace Trin
variable {R : Type*} [CommRing R]

def flux (D E : Euler R) (x v U V : R) := op x v U (D U) V (D V) (E V)
def U (x v w a b c : R) := f0 v*w^2 + B v*l1 v*(x*a) + B v*l2 v*(x*b) +
    B v*(l3 v*w^4)*(x*c)
def V (x v w a b c : R) := (72+1360*w) + m1 v*(x*a) + m2 v*(x*b) + m3 v*w^3*(x*c)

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
    (hc : (1+p3 v*w^2*x)*c = 1) (hw : j v*w=1) (dw : D w=0) (ew : E w= -(85*v)*w^2) :
    flux D E x v (B v*(l3 v*w^4)*(x*c)) (m3 v*w^3*(x*c)) = f3 x v*w^2 := by
    apply pole D E x v (p3 v*w^2) _ _ _ _ dx ex _ _ _ hc
    · rw [E.mul, E.pow, ew]
      have t' : -2*(85*v)^2*l3 v*j v^2 - m3 v*(E (p3 v)*j v-p3 v*2*(85*v)) =
          (8*l3 v-2*m3 v*j v)*p3 v := by
        simp only [p3, m3, l3, j, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
          Euler.pow, Euler.neg, ev]
        norm_num
        ring
      norm_num
      linear_combination w^6*t' +
        (2*(85*v)^2*l3 v*w^4*(j v*w+1) + m3 v*E (p3 v)*w^5 - 2*m3 v*p3 v*w^5)*hw
    · rw [E.mul, E.pow, ew]
      have t : x*(cu x v*B v*l3 v+cv x v*m3 v*j v+
            B v*A x*(E (m3 v)*j v-3*m3 v*(85*v)+8*l3 v-2*m3 v*j v)) =
          f3 x v*(j v^2+p3 v*x) := by
        simp only [p3, m3, l3, j, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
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
    flux D E x v (U x v w a b c) (V x v w a b c) = 8*v*(136*A x-585*e x) := by
  have dw : D w = 0 := by
    rw [D.inv hw]
    simp only [j, Euler.mul, Euler.num, Euler.add, dv, mul_zero, zero_mul, add_zero, neg_zero]
  have ew : E w = -(85*v)*w^2 := by
    rw [E.inv hw]
    simp only [j, Euler.mul, Euler.num, Euler.add, ev, zero_mul, zero_add, add_zero]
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
  rw [df, D.add, D.mul, D.num, D.num, dw, E.add, E.mul, E.num, E.num, ew]
  have t : cu x v*f0 v + cv x v*(72*j v^2+1360*j v) - B v*A x*1360*(85*v) +
      (f1 x v+f2 x v-8*v*(136*A x-585*e x))*j v^2 + f3 x v = 0 := by
    unfold cu cv A e g B f0 j f1 f2 f3
    ring
  linear_combination w^2*t -
    ((cv x v*72+f1 x v+f2 x v-8*v*(136*A x-585*e x))*(j v*w+1)+cv x v*1360*w)*hw
end Trin
namespace Trin
variable {R : Type*} [CommRing R]

theorem differential (D E : Euler R) (x v F G U V : R)
    (df : A x * D F = -e x * F) (ef : E F = 0) (dg : D G = 0)
    (eg : E (B v*G) = g v * G) (db : D (B v) = 0) (unit : IsUnit (A x))
    (h : op x v U (D U) V (D V) (E V) = 8*v*(136*A x-585*e x)) :
    (4-(85*v)^2*x)*(F*G*U+2*D (F*G*U)) - (85*v)^2*x*(F*G*U) +
      (E (F*(B v*G)*V)-2*D (F*(B v*G)*V)-F*(B v*G)*V) =
      8*v*((136*F+585*D F)*G) := by
  apply unit.mul_right_cancel
  rw [D.mul, D.mul F, dg, E.mul, E.mul F, ef, eg, D.mul _ V, D.mul F, D.mul (B v), db, dg]
  unfold op cu cv at h
  linear_combination F*G*h + (2*(4-(85*v)^2*x)*G*U-2*B v*G*V-8*v*585*G)*df

end Trin
namespace Trin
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
  rw [lift_cf, cf_F, Euler.mul, Euler.pow, Euler.neg, Euler.one,
    show (ld R).toAddMonoidHom (Arxiv.«2603.29973».T n 8 (-9) : LaurentSeries R) = 0 by
      rw [← zsmul_one, map_zsmul, show (ld R).toAddMonoidHom 1 = 0 from (ld R).one, smul_zero]]
  simp

theorem build (w a b c : P R)
    (hw : j (vp R)*w = 1) (ha : (1+p1 (vp R)*X)*a = 1)
    (hb : (1+p2 (vp R)*X)*b = 1) (hc : (1+p3 (vp R)*w^2*X)*c = 1) (n : ℕ) :
    (2*((n:R)+1)*↑(n+1).centralBinom)*diag n (ans w a b c) = 8*(S (n+1):R) := by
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
      (2*((n:R)+1)*↑(n+1).centralBinom)*diag n (ans w a b c) = 8*(S (n+1):R) := by
  have ht : IsUnit (j (vp R)) := by
    simpa only [j, vp, map_add, map_ofNat, map_mul] using hj.map C
  have ht' (p : P R) : IsUnit (1+p*X) := isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨w,hw⟩ := ht.exists_right_inv
  obtain ⟨a,ha⟩ := (ht' (p1 (vp R))).exists_right_inv
  obtain ⟨b,hb⟩ := (ht' (p2 (vp R))).exists_right_inv
  obtain ⟨c,hc⟩ := (ht' (p3 (vp R)*w^2)).exists_right_inv
  exact ⟨w,a,b,c,hw,ha,hb,hc,build w a b c hw ha hb hc n⟩
end
end Trin
namespace Trin
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

theorem v_unit : IsUnit (vX R) := by
  rw [vx_single]
  refine isUnit_iff_exists_inv.mpr ⟨HahnSeries.single (-1 : ℤ) 1, ?_⟩
  simp

theorem j_unit_aux (n : ℕ) (hn : n ≠ 0) (hr : (n:R) = 0) : IsUnit (j (vX R)) := by
  have ha : IsCoprime (j (vX R)) 2 := by
    obtain ⟨z,hz⟩ := (v_unit (R:=R)).exists_right_inv
    refine ⟨z,-42-z,?_⟩
    unfold j
    linear_combination 85*hz
  have hb (k : ℕ) : IsCoprime (j (vX R)) (2*k+1) := by
    have hu : IsUnit (1+((k:R⟦X⟧)+1)*85*X) := isUnit_iff_constantCoeff.mpr (by simp)
    have ht := hu.map (hp R)
    simp only [map_add,map_one,map_mul,map_natCast,map_ofNat] at ht
    obtain ⟨z,hz⟩ := ht.exists_right_inv
    refine ⟨z*(k+1),-z,?_⟩
    unfold j vX
    linear_combination hz
  obtain ⟨e,d,⟨k,hk⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have h : (n:LaurentSeries R) = 0 := by
    simpa using congrArg (HahnSeries.C : R →+* LaurentSeries R) hr
  apply isCoprime_zero_right.mp
  rw [← h, he, hk]
  push_cast
  exact ha.pow_right.mul_right (hb k)

theorem j_unit {n : ℕ} (hn : n ≠ 0) : IsUnit (j (vX (ZMod n))) :=
  j_unit_aux n hn (ZMod.natCast_self n)

end
end Trin
namespace Trin
section
variable {R : Type*} [CommRing R] [CharP R 8]
def stepQ (v : R) := v^2*(1-v)^2
theorem u0_mod (v w : R) (hw : j v*w=1) :
    f0 v*w^2 = 6+6*v := by
  have t : j v ^ 2 * (6+6*v) = f0 v := by unfold j f0; grind
  rw [← t]
  linear_combination (6+6*v)*(j v*w+1)*hw

theorem mod_lin (x v w : R) (hw : j v*w=1) :
    (l2 v*(1+p3 v*w^2*x)+l3 v*w^4*(1+p2 v*x)) =
    4*v-2*v^2*(1+v)*x := by
  have t : l2 v*(j v^4+p3 v*j v^2*x)+l3 v*(1+p2 v*x) =
      (4*v-2*v^2*(1+v)*x)*j v^4 := by
    unfold j l2 p3 l3 p2
    grind
  linear_combination w^4*t +
    ((4*v-2*v^2*(1+v)*x-l2 v)*(j v*w+1)*((j v*w)^2+1) -
      l2 v*p3 v*w^2*x*(j v*w+1))*hw

theorem mod_quad (x v w : R) (hw : j v*w=1) :
    2*((1+p2 v*x)*(1+p3 v*w^2*x)) = 2*(1-stepQ v*x^2) := by
  have t : 2*((1+p2 v*x)*(j v^2+p3 v*x)) = 2*(1-stepQ v*x^2)*j v^2 := by
    unfold j p2 p3 stepQ
    grind
  linear_combination w^2*t + 2*((1-stepQ v*x^2)-(1+p2 v*x))*(j v*w+1)*hw

theorem U_mod (x v w a b c : R)
    (hw : j v*w = 1) (hb : (1+p2 v*x)*b=1) (hc : (1+p3 v*w^2*x)*c=1) :
    (1-stepQ v*x^2)*(U x v w a b c - (6+6*v)) =
      B v*x*(4*v - 2*v^2*(1+v)*x) := by
  have h1 : l1 v = 0 := by unfold l1; grind
  unfold U
  rw [h1, u0_mod _ _ hw, mul_zero, zero_mul, add_zero]
  let L := l2 v*b+l3 v*w^4*c
  have h : L = (4*v-2*v^2*(1+v)*x)*(b*c) := by
    unfold L
    linear_combination b*c*mod_lin x v w hw - l2 v*b*hc - l3 v*w^4*c*hb
  have ht : 2*(1-stepQ v*x^2)*(b*c) = 2 := by
    linear_combination -(b*c)*mod_quad x v w hw + 2*(1+p3 v*w^2*x)*c*hb + 2*hc
  rw [show 6+6*v+B v*l2 v*(x*b)+B v*(l3 v*w^4)*(x*c)-(6+6*v) = B v*x*L by unfold L; ring, h]
  linear_combination B v*x*(2*v-v^2*(1+v)*x)*ht
end
end Trin
namespace Trin
section
variable {R : Type*} [CommRing R]
def stepJ (x v : R) := 1-stepQ v*x^2
def q1 (v : R) := v^2-3*v^3+2*v^4
def K (x v : R) := 2*v*(1+v)*x-v^2*B v*x^2
def K1 (x v : R) := (v+2*v^2)*x-(v^2-21*v^3+170*v^4)*x^2

theorem mod_diff_aux (E : Euler R) (x v y h : R)
    (ex : E x = 0) (ev : E v = v) (hh : 2*E h = 0) (hf : 4*h=4)
    (he : stepJ x v * (y-6*h) = 2*h*K x v) :
    stepJ x v * (stepJ x v * E y) =
      4*K1 x v*stepJ x v + 4*q1 v*x^2*K x v := by
  have j' : E (stepJ x v) = -2*q1 v*x^2 := by
    simp only [stepJ, stepQ, q1, Euler.sub, Euler.one, Euler.mul, Euler.pow, ex, ev]
    norm_num
    ring
  have k' : E (K x v) = 2*K1 x v := by
    simp only [K, K1, B, Euler.add, Euler.sub, Euler.one, Euler.num, Euler.mul, Euler.pow, ex,ev]
    norm_num
    ring
  have h' := congrArg E.toAddMonoidHom he
  rw [E.mul, E.mul _ (K x v), E.sub, E.mul 6, E.mul 2 h, E.num, E.num, j', k'] at h'
  have h1 : stepJ x v * E y = 4*K1 x v + 2*q1 v*x^2*(y-6*h) := by
    linear_combination h'+(3*stepJ x v+K x v)*hh+K1 x v*hf
  rw [h1]
  linear_combination 2*q1 v*x^2*he+q1 v*x^2*K x v*hf

theorem mod_diff [CharP R 8] (E : Euler R) (x v w a b c z : R)
    (ex : E x = 0) (ev : E v = v) (hh : 2*E ((1+v)*z) = 0) (hf : 4*((1+v)*z)=4)
    (hw : j v*w=1) (hb : (1+p2 v*x)*b=1) (hc : (1+p3 v*w^2*x)*c=1) :
    stepJ x v * (stepJ x v * E (z*U x v w a b c)) =
      4*K1 x v*stepJ x v + 4*q1 v*x^2*K x v := by
  apply mod_diff_aux _ _ _ _ _ ex ev hh hf
  have h := U_mod x v w a b c hw hb hc
  have t : 4*B v = 4*(1+v)^2 := by unfold B; grind
  unfold stepJ K
  linear_combination z*h+z*v*x*t
end
end Trin
namespace Trin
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

theorem char_ps [CharP R 8] : CharP R⟦X⟧ 8 := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff R 8 n]
  exact ⟨fun h => by simpa using congrArg (constantCoeff (R:=R)) h,
    fun h => by simpa using congrArg (C : R →+* R⟦X⟧) h⟩

abbrev M := ZMod 8

def H (R : Type*) [CommRing R] : R⟦X⟧ := (1+X)*G R

theorem sqH : H M ^ 2 = 1+4*X^2*G M^2 := by
  haveI : CharP M⟦X⟧ 8 := char_ps
  have h := sqG (R:=M)
  unfold B at h
  unfold H
  grind

theorem rd_H : 2 * rd M (H M) = 0 := by
  have h := congrArg (rd M).toAddMonoidHom sqH
  simp only [Euler.pow, Euler.mul, Euler.num, Euler.one, Euler.add, rd_X] at h
  norm_num at h
  have hu : IsUnit (H M) := isUnit_iff_constantCoeff.mpr (by simp [H, G])
  apply hu.mul_right_cancel
  haveI : CharP M⟦X⟧ 8 := char_ps
  grind

theorem four_H : 4*H M = 4 := by
  let f := ZMod.castHom (show 2 ∣ 8 by decide) (ZMod 2)
  have h : PowerSeries.map f (H M)^2 = 1^2 := by
    rw [← map_pow, sqH]
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
    have hz : (4 : (ZMod 2)⟦X⟧) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)⟦X⟧)
        (show (4:ZMod 2) = 0 by decide)
    rw [hz]
    ring
  have h2 : PowerSeries.map f (H M) = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h' | h'
    · exact h'
    · rw [h']
      simpa only [map_one, map_neg] using congrArg (C : ZMod 2 →+* (ZMod 2)⟦X⟧)
        (show (-1:ZMod 2) = 1 by decide)
  have z : ∀ a : M, f a = 0 → 4*a = 0 := by decide
  suffices 4*(H M-1) = 0 by linear_combination this
  ext n
  rw [coeff_ofNat_mul, map_zero]
  apply z
  rw [← coeff_map, map_sub, h2, map_one, sub_self, map_zero]
end
end Trin
namespace Trin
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

theorem small_F : F (LaurentSeries R) ∈ small R := by
  intro n i hi
  rw [cf_F]
  have t : (-1:LaurentSeries R)^n*(Arxiv.«2603.29973».T n 8 (-9):LaurentSeries R) =
      HahnSeries.single 0 ((-1:R)^n * (Arxiv.«2603.29973».T n 8 (-9):R)) := by
    rw [← HahnSeries.C_apply]
    simp only [map_mul, map_pow, map_neg, map_one, map_intCast]
  rw [t, HahnSeries.coeff_single, if_neg (by omega)]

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
end
end Trin
namespace Trin
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]
theorem fixed_F8 : liftEu (ld R) (F (LaurentSeries R)) = 0 := by
  ext n
  rw [lift_cf, cf_F, Euler.mul, Euler.pow, Euler.neg, Euler.one,
    show (ld R).toAddMonoidHom (Arxiv.«2603.29973».T n 8 (-9) : LaurentSeries R) = 0 by
      rw [← zsmul_one, map_zsmul, show (ld R).toAddMonoidHom 1 = 0 from (ld R).one, smul_zero]]
  simp


theorem poly_mem (s : Subring R) (y z : R) (hy : y ∈ s) (hz : z ∈ s) :
    4*(y+2*z-(y^2-21*y*z+170*z^2))*(1-(y-z)^2) +
      4*(y^2-3*y*z+2*z^2)*(2*(y+z)-(y^2-14*y*z+85*z^2)) ∈ s := by
  repeat' first | exact hy | exact hz | exact s.one_mem | apply ofNat_mem |
    apply s.add_mem | apply s.sub_mem | apply s.mul_mem | apply s.pow_mem

theorem small_solution (T : P R)
    (h : stepJ X (vp R) * (stepJ X (vp R) * T) =
      4*K1 X (vp R)*stepJ X (vp R) + 4*q1 (vp R)*X^2*K X (vp R)) :
    T ∈ small R := by
  let y : P R := vp R * X
  let z : P R := vp R ^ 2 * X
  have hy : y ∈ small R := small_vX
  have hz : z ∈ small R := small_vvX
  have hQ : stepQ (vp R)*X^2 = (y-z)^2 := by unfold stepQ y z; ring
  have hK : K X (vp R) = 2*(y+z)-(y^2-14*y*z+85*z^2) := by unfold K B y z; ring
  have hK1 : K1 X (vp R) = y+2*z-(y^2-21*y*z+170*z^2) := by unfold K1 y z; ring
  have hq : 4*q1 (vp R)*X^2 = 4*(y^2-3*y*z+2*z^2) := by unfold q1 y z; ring
  have ht : stepQ (vp R)*X^2 ∈ small R := hQ.symm ▸ (small R).pow_mem ((small R).sub_mem hy hz) 2
  have ht0 : coeff 0 (stepQ (vp R)*X^2) = 0 := by simp
  apply small_div ht ht0
  apply small_div ht ht0
  unfold stepJ at h
  rw [h,hQ,hK,hK1,hq]
  exact poly_mem (small R) y z hy hz

theorem char_la [CharP R 8] : CharP (LaurentSeries R) 8 := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff R 8 n, ← map_natCast (HahnSeries.C : R →+* LaurentSeries R) n]
  constructor
  · intro h
    have t := congrArg (fun x : LaurentSeries R => x.coeff 0) h
    simpa only [HahnSeries.C_apply,HahnSeries.coeff_single,if_true, HahnSeries.coeff_zero] using t
  · intro h
    rw [h, map_zero]

theorem hgp :
    (1+vp M)*gp M = C (hp M (H M)) := by
  simp only [H,vp,gp,vX,map_mul,map_add,map_one]

theorem hgp_der :
    2*liftEu (ld M) ((1+vp M)*gp M) = 0 := by
  rw [hgp, lift_C, vd]
  have h := congrArg (fun z => (C (hp M z) : P M)) rd_H
  simpa only [map_ofNat, map_mul, map_zero] using h

theorem hgp_four : 4*((1+vp M)*gp M) = 4 := by
  rw [hgp]
  have h := congrArg (fun z => (C (hp M z) : P M)) four_H
  simpa only [map_ofNat, map_mul] using h

theorem odd_inv (n : ℕ) (t : M) (ht : (2*(n:M)+1)*t = 0) : t = 0 := by
  have hh : ∀ a t : M, (2*a+1)*t = 0 → t = 0 := by decide
  exact hh _ _ ht

theorem vanishing (w a b c : P M)
    (hw : j (vp M)*w = 1) (hb : (1+p2 (vp M)*X)*b=1)
    (hc : (1+p3 (vp M)*w^2*X)*c=1) (n : ℕ) :
    diag n (F _ * gp M * U X (vp M) w a b c) = 0 := by
  haveI : CharP (LaurentSeries M) 8 := char_la
  haveI : CharP (P M) 8 := char_ps
  have ev : liftEu (ld M) (vp M) = vp M := by unfold vp; rw [lift_C, vd_X]
  have h := mod_diff (liftEu (ld M)) X (vp M) w a b c (gp M)
    (lift_X _) ev hgp_der hgp_four hw hb hc
  apply odd_inv n
  rw [← diag_E, mul_assoc, Euler.mul, fixed_F8, zero_mul, zero_add]
  exact small_diag ((small M).mul_mem small_F (small_solution _ h)) _
end
end Trin
namespace Trin
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]
theorem mapF {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f (F R) = F S := by
  ext n
  rw [coeff_map, cf_F, cf_F, map_mul, map_pow, map_neg, map_one, map_intCast]

theorem mod_zero (f : R →+* M) (w a b c : P R)
    (hw : j (vp R)*w = 1) (hb : (1+p2 (vp R)*X)*b=1)
    (hc : (1+p3 (vp R)*w^2*X)*c=1) (n : ℕ) :
    f (diag n (F _ * gp R * U X (vp R) w a b c)) = 0 := by
  let L := PowerSeries.map (hmap f)
  have hx : L X = X := map_X _
  have hv : L (vp R) = vp M := by
    simp only [L, vp, vX, map_C, hmap_hp, map_X]
  have hg : L (gp R) = gp M := by
    simp only [L, gp, map_C, hmap_hp, mapG]
  have hf : L (F (LaurentSeries R)) = F (LaurentSeries M) := mapF _
  have hm (Y : P R) : f (diag n Y) = diag n (L Y) := by
    rw [diag_val, diag_val, show L Y = PowerSeries.map (hmap f) Y by rfl,
      coeff_map, hmap_cf]
  have ht := congrArg L hw
  have hu := congrArg L hb
  have hq := congrArg L hc
  rw [hm]
  simp only [U, j, p2, p3, B, f0, l1, l2, l3, map_one, map_ofNat, map_add, map_mul, map_pow,
    map_sub, map_neg, hx, hv, hg, hf] at ht hu hq ⊢
  exact vanishing (L w) (L a) (L b) (L c) ht hu hq n
end
end Trin
open Arxiv.«2603.29973»
namespace Trin

theorem energy (b : ℤ) (n : ℕ) :
    (T (n+1) b (-9) - b*T n b (-9))^2 + 36*(T n b (-9))^2 ≤
      36*(b^2+36)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x := T n b (-9)
    let y := T (n+1) b (-9)
    let z := T (n+2) b (-9)
    have e : ((n:ℤ)+2)*(z-b*y) = (n+1)*(b*y-(b^2+36)*x) := by
      unfold x y z
      linear_combination recT n b (-9)
    have f : (z-b*y)^2 ≤ (b*y-(b^2+36)*x)^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < ((n:ℤ)+2)^2 by positivity)
      rw [← mul_pow, e, mul_pow]
      gcongr <;> omega
    rw [pow_succ (b^2+36), ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    change (z-b*y)^2 + 36*y^2 ≤ ((y-b*x)^2 + 36*x^2)*(b^2+36)
    linear_combination f

theorem boundT (b : ℤ) (n : ℕ) :
    (T n b (-9))^2 ≤ (b^2+36)^n := by
  linarith [energy b n, sq_nonneg (T (n+1) b (-9) - b*T n b (-9))]

theorem boundProd (n : ℕ) :
    |(-1:ℤ)^n * ((n.centralBinom:ℤ) * T n 8 (-9) * T (2*n) 7 (-9))| ≤ 3400^n := by
  have h1 : |T n 8 (-9)| ≤ (10:ℤ)^n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, ← pow_mul, mul_comm, pow_mul]
    exact boundT 8 n
  have h2 : |T (2*n) 7 (-9)| ≤ (85:ℤ)^n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, ← pow_mul, mul_comm n 2]
    exact boundT 7 (2*n)
  have h3 : |(n.centralBinom:ℤ)| ≤ (4:ℤ)^n := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.centralBinom_le_four_pow n
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_mul,
      show (3400:ℤ) = 4*10*85 by rfl, mul_pow, mul_pow]
  gcongr

end Trin
open Arxiv.«2603.29973» Finset
namespace Trin

theorem run_S (n : ℕ) : (run n).1 = S n := by rw [run_eq]
theorem lower (n : ℕ) (hn : 7 ≤ n) : 700 * (n:ℤ) * 3400^(n-1) ≤ S n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← run_S]
    decide +kernel
  | succ n hn ih =>
    rw [stepS]
    have h := (abs_le.mp (boundProd n)).1
    have hu := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 585 * n + 136 by positivity)
    have hv := mul_le_mul_of_nonneg_left ih (show (0:ℤ) ≤ 7225 by decide)
    apply le_trans _ (add_le_add hv hu)
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        show (3400:ℤ)^n = 3400^(n-1)*3400 by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    have ha : (700 * ((n:ℤ)+1) + (585*n+136))*3400 ≤ 7225 * (700*n) := by omega
    linear_combination (3400:ℤ)^(n-1)*ha

theorem positive (n : ℕ) (hn : 0 < n) :
    0 < ∑ k ∈ range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9)) := by
  change 0 < S n
  by_cases h : 7 ≤ n
  · exact lt_of_lt_of_le (by positivity) (lower n h)
  · rw [← run_S]
    interval_cases n <;> decide +kernel

end Trin
open Arxiv.«2603.29973» Finset
namespace Trin

def D (n : ℕ) : ℤ := 2 * (n:ℤ) * n.centralBinom

theorem goal_iff (n : ℕ) (hn : 0 < n) :
    (∃ z : ℤ, 0 < z ∧
      ∑ k ∈ range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
        ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9)) =
      (2 * n * Nat.centralBinom n : ℤ) * z) ↔ D n ∣ S n := by
  constructor
  · rintro ⟨z, _, h⟩
    exact ⟨z, h⟩
  · rintro ⟨z, h⟩
    refine ⟨z, ?_, h⟩
    have h1 : 0 < S n := positive n hn
    rw [h] at h1
    exact pos_of_mul_pos_right h1 (by unfold D; positivity)

noncomputable def test (n : ℕ) : Bool :=
  decide ((run n).1 % (2 * (n:ℤ) * (run n).2.1) = 0)

theorem test_iff (n : ℕ) : test n = true ↔ D n ∣ S n := by
  unfold test D
  rw [decide_eq_true_eq, run_eq, Int.dvd_iff_emod_eq_zero]

end Trin

open Arxiv.«2603.29973»
namespace Trin

theorem cancel_mod (d : ℕ) (s : ℤ) (t : ZMod (8*d))
    (h : (d:ZMod (8*d))*t = 8*(s:ZMod (8*d)))
    (h0 : ZMod.castHom (dvd_mul_right 8 d) M t = 0) :
    (d:ℤ) ∣ s := by
  let a : ℤ := ZMod.cast t
  have ha : (a : ZMod (8*d)) = t := ZMod.intCast_zmod_cast _
  rw [← ha, map_intCast] at h0
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd a 8).mp h0
  obtain ⟨z,hz⟩ := ht
  have hh : ((8*s : ℤ) : ZMod (8*d)) = 0 := by
    rw [Int.cast_mul, Int.cast_ofNat, ← h, ← ha, hz, Int.cast_mul, Int.cast_natCast]
    rw [← mul_assoc, mul_comm (d:ZMod (8*d)), ← Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  rw [Nat.cast_mul, Nat.cast_ofNat] at hd
  exact (mul_dvd_mul_iff_left (show (8:ℤ) ≠ 0 by decide)).mp hd

theorem divides (n : ℕ) (hn : 0 < n) : D n ∣ S n := by
  obtain _ | n := n
  · omega
  let d := 2*(n+1)*(n+1).centralBinom
  have hd : 8*d ≠ 0 := by
    have := Nat.centralBinom_pos (n+1)
    unfold d
    positivity
  obtain ⟨w,a,b,c,hw,ha,hb,hc,h⟩ := existence n (j_unit hd)
  have h' : (d:ZMod (8*d))*diag n (ans w a b c) = 8*(S (n+1):ZMod (8*d)) := by
    simpa only [d,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using h
  have ht := cancel_mod d (S (n+1)) _ h' (mod_zero _ w a b c hw hb hc n)
  simpa only [D, d, Nat.cast_mul, Nat.cast_ofNat] using ht

theorem integrality_two_proved (n : ℕ) (hn : 0 < n) : ∃ z : ℤ, 0 < z ∧
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9)) =
    (2 * n * Nat.centralBinom n : ℤ) * z :=
  (goal_iff n hn).mpr (divides n hn)

end Trin
namespace Trin
section
variable {R : Type*} [CommRing R]

def den16 (x v : R) := 1 + 4*(1+v^2)*x + (4+7*v^2+6*v^3+3*v^4)*x^2
def num16 (x v : R) := 6 + 12*(v+v^2)*x + 8*(v+v^3+v^4)*x^2
def lin16 (x v : R) := 8+4*v+(8+6*v^2+14*v^3)*x

variable [CharP R 16]

theorem a16 (v w r : R) (hw : j v*w=1) (hr : v*r=1) :
    f0 v*w^2 = 6*(1+v)+8*(1+v)^2*r^2 := by
  have t : v^2*f0 v = j v^2*(6*(1+v)*v^2+8*(1+v)^2) := by unfold j f0; grind
  apply (isUnit_iff_exists_inv.mpr ⟨r,hr⟩).pow 2 |>.mul_right_cancel
  linear_combination w^2*t + (6*(1+v)*v^2+8*(1+v)^2)*(j v*w+1)*hw -
    8*(1+v)^2*(v*r+1)*hr

theorem b16 (x v w : R) (hw : j v*w=1) :
    l2 v*(1+p3 v*w^2*x)+l3 v*w^4*(1+p2 v*x) = lin16 x v := by
  have t : l2 v*(j v^4+p3 v*j v^2*x)+l3 v*(1+p2 v*x) =
      lin16 x v*j v^4 := by
    unfold j l2 p3 l3 p2 lin16
    grind
  linear_combination w^4*t +
    ((lin16 x v-l2 v)*(j v*w+1)*((j v*w)^2+1) -
      l2 v*p3 v*w^2*x*(j v*w+1))*hw

theorem c16 (x v w : R) (hw : j v*w=1) :
    2*((1+p2 v*x)*(1+p3 v*w^2*x)) = 2*den16 x v := by
  have t : 2*((1+p2 v*x)*(j v^2+p3 v*x)) = 2*den16 x v*j v^2 := by
    unfold j p2 p3 den16
    grind
  linear_combination w^2*t + 2*(den16 x v-(1+p2 v*x))*(j v*w+1)*hw

theorem combine16 (x v w b c d : R)
    (hw : j v*w=1) (hb : (1+p2 v*x)*b=1) (hc : (1+p3 v*w^2*x)*c=1)
    (hd : den16 x v*d=1) :
    6*(1+v) + B v*l2 v*(x*b) + B v*(l3 v*w^4)*(x*c) =
    (1+v)*num16 x v*d := by
  have h : l2 v*b+l3 v*w^4*c = lin16 x v*(b*c) := by
    linear_combination b*c*b16 x v w hw - l2 v*b*hc - l3 v*w^4*c*hb
  have ht : 2*den16 x v*(b*c) = 2 := by
    linear_combination -(b*c)*c16 x v w hw + 2*(1+p3 v*w^2*x)*c*hb + 2*hc
  have he : 2*(b*c) = 2*d := by linear_combination d*ht - 2*b*c*hd
  have hl : lin16 x v*(b*c) = lin16 x v*d := by
    unfold lin16
    linear_combination (4+2*v+(4+3*v^2+7*v^3)*x)*he
  have t : 6*(1+v)*den16 x v + B v*x*lin16 x v = (1+v)*num16 x v := by
    unfold B lin16 num16 den16
    grind
  linear_combination B v*x*(h+hl) + d*t - 6*(1+v)*hd

theorem gu16 (x v w a b c d r z l : R)
    (hw : j v*w=1) (hb : (1+p2 v*x)*b=1) (hc : (1+p3 v*w^2*x)*c=1)
    (hd : den16 x v*d=1) (hr : v*r=1) (hl : (1+v)*z=1+2*l) :
    z*U x v w a b c = (1+v)*z*(num16 x v*d)+8*(r^2+r+(1+v)*x*a) := by
  have hz : 8*((1+v)*z) = 8 := by grind
  have hi : B v*l1 v = 8*(1+v)^2 := by unfold B l1; grind
  unfold U
  rw [hi, a16 v w r hw hr]
  linear_combination z*combine16 x v w b c d hw hb hc hd +
    (1+v)*(r^2+x*a)*hz + 8*r*hr
end
end Trin
namespace Trin
section
variable {R : Type*} [CommRing R]

def rest16 (x v z l d : R) := v^2*z^3*d + l*(v*x*d+v^2*(1+v)*x^2*d^2)

theorem dH16 (E : Euler R) (v z : R)
    (ev : E v = v) (hg : E (B v*z) = g v*z) (hs : B v*z*z=1) :
    E ((1+v)*z) = (8*v-92*v^2)*z^3 := by
  have hB : E (B v) = 2*g v := by
    simp only [B, g, Euler.add, Euler.sub, Euler.mul, Euler.one, Euler.num, Euler.pow, ev]
    norm_num
    ring
  rw [E.mul, hB] at hg
  have hz : E z = -g v*z^3 := by
    linear_combination z^2*hg - E z*hs
  rw [E.mul, E.add, E.one, ev, hz]
  unfold B at hs
  unfold g
  linear_combination -v*z*hs

variable [CharP R 16]

theorem dQuot16 (E : Euler R) (x v d : R) (ex : E x = 0) (ev : E v = v)
    (hd : den16 x v*d=1) :
    2*E (num16 x v*d) = 8*(v*x*d+v^2*(1+v)*x^2*d^2) := by
  rw [E.mul, E.inv hd]
  simp only [den16, num16, Euler.add, Euler.mul, Euler.one, Euler.num, Euler.pow, ev, ex]
  norm_num
  grind

theorem dMain16 (E : Euler R) (x v z l d : R) (ex : E x = 0) (ev : E v = v)
    (hd : den16 x v*d=1) (hl : (1+v)*z=1+2*l)
    (hg : E (B v*z) = g v*z) (hs : B v*z*z=1) :
    E ((1+v)*z*(num16 x v*d)) = E (num16 x v*d)+8*rest16 x v z l d := by
  have h : (8*v-92*v^2)*z^3*(num16 x v*d) = 8*(v^2*z^3*d) := by
    unfold num16
    grind
  rw [E.mul, dH16 E v z ev hg hs, h, hl]
  unfold rest16
  linear_combination l*dQuot16 E x v d ex ev hd
end
end Trin

namespace Trin
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

theorem small_E16 {Y : P R} (hy : Y ∈ small R) :
    liftEu (ld R) Y ∈ small R := by
  intro n i hi
  rw [lift_cf, ld_cf, small_spec hy n i hi, mul_zero]

theorem small_polys16 (s : Subring R) (x y z : R) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    (4*(x+z)+(4*x^2+7*y^2+6*y*z+3*z^2)) ∈ s ∧
    6 + 12*(y+z) + 8*(x*y+y*z+z^2) ∈ s := by
  constructor <;> repeat' first | apply s.add_mem | exact hx | exact hy | exact hz | apply ofNat_mem | apply s.mul_mem | apply s.pow_mem

theorem get_d16 : ∃ d : P R, den16 X (vp R)*d=1 ∧ num16 X (vp R)*d ∈ small R := by
  let v := vp R
  have hu : IsUnit (den16 X v) := isUnit_iff_constantCoeff.mpr (by simp [den16])
  obtain ⟨d,hd⟩ := hu.exists_right_inv
  refine ⟨d,hd,?_⟩
  have hh := small_polys16 (small R) X (v*X) (v^2*X) small_X small_vX small_vvX
  have hn : num16 X v ∈ small R := by
    convert hh.2 using 1
    unfold num16
    ring
  apply (small R).mul_mem hn
  have ht : den16 X v - 1 ∈ small R := by
    convert hh.1 using 1
    unfold den16
    ring
  apply small_div ((small R).neg_mem ht) (by simp [den16])
  rw [show 1 - -(den16 X v-1) = den16 X v by ring, hd]
  exact (small R).one_mem

theorem small_extra16 (a : P R) (ha : (1+p1 (vp R)*X)*a=1) :
    ∃ r : P R, vp R*r=1 ∧ 8*(r^2+r+(1+vp R)*X*a) ∈ small R := by
  let r : P R := C (HahnSeries.single (-1:ℤ) 1)
  have hr : vp R*r=1 := by
    rw [vp, vx_single, show r = _ from rfl, ← map_mul]
    simp
  have hs : r ∈ small R := by
    intro n i hi
    unfold r
    rw [coeff_C]
    split
    · rw [HahnSeries.coeff_single, if_neg (by omega)]
    · simp
  have ht : p1 (vp R)*X ∈ small R := by
    rw [p1, add_mul, one_mul, mul_assoc]
    exact (small R).add_mem ((small R).mul_mem (ofNat_mem _ _) small_vX) small_X
  have hA : a ∈ small R := by
    apply small_div ((small R).neg_mem ht) (by simp)
    rw [sub_neg_eq_add, ha]
    exact (small R).one_mem
  have hx : (1+vp R)*X ∈ small R := by
    rw [add_mul, one_mul]
    exact (small R).add_mem small_X small_vX
  refine ⟨r,hr,?_⟩
  exact (small R).mul_mem (ofNat_mem _ _)
    ((small R).add_mem ((small R).add_mem ((small R).pow_mem hs _) hs)
      ((small R).mul_mem hx hA))

theorem gp_sq16 : B (vp R)*gp R*gp R = 1 := by
  have h := congrArg (fun z => (C (hp R z) : P R)) (sqG (R:=R))
  simp only [B, map_mul, map_sub, map_add, map_ofNat, map_pow, map_one] at h
  exact h

theorem diag16 [CharP (P R) 16] (w a b c l : P R)
    (hw : j (vp R)*w = 1) (ha : (1+p1 (vp R)*X)*a=1)
    (hb : (1+p2 (vp R)*X)*b=1) (hc : (1+p3 (vp R)*w^2*X)*c=1)
    (hl : (1+vp R)*gp R=1+2*l) (n : ℕ) :
    ∃ d : P R, den16 X (vp R)*d=1 ∧
      (2*(n:R)+1)*diag n (ans w a b c) =
        8*diag n (F _ * rest16 X (vp R) (gp R) l d) := by
  obtain ⟨d,hd,hs⟩ := get_d16 (R:=R)
  obtain ⟨r,hr,ht⟩ := small_extra16 a ha
  have ev : liftEu (ld R) (vp R) = vp R := by unfold vp; rw [lift_C, vd_X]
  have h := dMain16 (liftEu (ld R)) X (vp R) (gp R) l d (lift_X _) ev hd hl deriv_gp gp_sq16
  refine ⟨d,hd,?_⟩
  rw [← diag_E, ans, mul_assoc, Euler.mul, fixed_F, zero_mul, zero_add,
    gu16 X (vp R) w a b c d r (gp R) l hw hb hc hd hr hl, Euler.add, h,
    mul_add, mul_add, map_add, map_add,
    small_diag ((small R).mul_mem small_F (small_E16 hs)),
    small_diag ((small R).mul_mem small_F (small_E16 ht)), zero_add, add_zero,
    mul_left_comm _ (8:P R), diag_num]
end
end Trin
namespace Trin
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]
abbrev BitR := ZMod 2
abbrev R16 := ZMod 16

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

theorem F_bit : F (LaurentSeries BitR) = 1 := by
  letI := laChar BitR 2
  letI := psChar (LaurentSeries BitR) 2
  have h := congrArg (PowerSeries.map (Int.castRingHom (LaurentSeries BitR))) squareF_int
  have h1 : F (LaurentSeries BitR) ^ 2 = 1^2 := by
    simp only [A, map_mul, map_add, map_ofNat, map_pow, map_one, map_X, mapF] at h
    grind
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with he | he
  · exact he
  · simpa only [CharTwo.neg_eq] using he

theorem G_bit : (1+X)*G BitR=1 := by
  letI := psChar BitR 2
  have h : ((1+X)*G BitR)^2=1^2 := by
    have ht := sqG (R:=BitR)
    unfold B at ht
    grind
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · exact he
  · simpa only [CharTwo.neg_eq] using he

theorem half_H : ∃ L : ℤ⟦X⟧, (1+X)*G ℤ=1+2*L := by
  let f := (1+X)*G ℤ-1
  have hm : PowerSeries.map (Int.castRingHom BitR) f = 0 := by
    simp only [f, map_sub, map_mul, map_add, map_one, map_X, mapG, G_bit, sub_self]
  have h (n : ℕ) : 2 ∣ coeff n f := by
    have h1 := congrArg (coeff n) hm
    rw [coeff_map, map_zero, Int.coe_castRingHom] at h1
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1
  choose l hl using h
  refine ⟨mk l, ?_⟩
  suffices f = 2*mk l by unfold f at this; linear_combination this
  ext n
  rw [coeff_ofNat_mul, coeff_mk, hl]

def reduceL (R : Type*) [CommRing R] (L : ℤ⟦X⟧) := PowerSeries.map (Int.castRingHom R) L

theorem reduceL_eq (L : ℤ⟦X⟧) (hl : (1+X)*G ℤ=1+2*L) :
    (1+X)*G R = 1+2*reduceL R L := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) hl
  simpa only [reduceL, map_add, map_mul, map_X, mapG, map_one, map_ofNat] using h

theorem L_square (L : ℤ⟦X⟧) (hl : (1+X)*G ℤ=1+2*L) :
    reduceL BitR L = reduceL BitR L ^ 2 + (X * G BitR)^2 := by
  have ht : B X*(L+L^2) = 4*X-21*X^2 := by
    have h : B X*((1+X)*G ℤ)^2 = (1+X)^2 := by
      linear_combination (1+X)^2*sqG (R:=ℤ)
    rw [hl] at h
    apply mul_left_cancel₀ (show (4:ℤ⟦X⟧) ≠ 0 by intro e; have := congrArg (constantCoeff (R:=ℤ)) e; rw [map_ofNat, map_zero] at this; omega)
    unfold B at *
    linear_combination h
  have h := congrArg (PowerSeries.map (Int.castRingHom BitR)) ht
  simp only [map_add, map_mul, map_sub, map_X, map_ofNat, map_pow, B, map_one] at h
  letI := psChar BitR 2
  have h1 : (1+X)^2 * (reduceL BitR L + reduceL BitR L^2) = X^2 := by
    unfold reduceL
    grind
  have h2 : reduceL BitR L + reduceL BitR L^2 = (X*G BitR)^2 := by
    linear_combination G BitR^2*h1 -
      ((1+X)*G BitR+1)*(reduceL BitR L + reduceL BitR L^2)*G_bit
  grind
end
end Trin
namespace Trin
noncomputable section
open PowerSeries

theorem square_even (f : BitR⟦X⟧) (m : ℕ) : coeff (2*m) (f^2) = coeff m f := by
  rw [← map_frobenius_expand 2 (by decide), coeff_map, coeff_expand_mul]
  exact (show ∀ a : BitR, frobenius BitR 2 a = a by decide) _

theorem square_odd (f : BitR⟦X⟧) (m : ℕ) : coeff (2*m+1) (f^2) = 0 := by
  rw [← map_frobenius_expand 2 (by decide), coeff_map, coeff_expand_of_not_dvd _ _ _ (by omega), map_zero]

theorem high_zero (n k : ℕ) (h : n < k) : coeff k ((1+X : BitR⟦X⟧)^n) = 0 := by
  induction n generalizing k with
  | zero => rw [pow_zero, coeff_one, if_neg (by omega)]
  | succ n ih =>
    obtain _ | k := k
    · omega
    rw [pow_succ, mul_add, mul_one, map_add, coeff_succ_mul_X, ih _ (by omega),
      ih _ (by omega), add_zero]

theorem G_high (m : ℕ) : coeff m (G BitR*(1+X)^m) = if m=0 then 1 else 0 := by
  cases m with
  | zero => simp [G]
  | succ m =>
    rw [pow_succ', ← mul_assoc, mul_comm (G BitR), G_bit, one_mul,
      high_zero _ _ (by omega), if_neg (by omega)]

def Ltop (L : BitR⟦X⟧) (m : ℕ) := coeff (2*m+2) (L*(1+X)^(2*m))

section
variable (L : BitR⟦X⟧) (hL : L=L^2+(X*G BitR)^2)
include hL

theorem even_Lprod (m : ℕ) :
    L*(1+X)^(2*m) = (L*(1+X)^m)^2 + (X*G BitR*(1+X)^m)^2 := by
  conv_lhs => lhs; rw [hL]
  rw [Nat.mul_comm, pow_mul, add_mul, mul_pow L, mul_pow (X*G BitR)]

theorem odd_Lprod (m k : ℕ) : coeff (2*k+1) (L*(1+X)^(2*m)) = 0 := by
  rw [even_Lprod L hL, map_add, square_odd, square_odd, add_zero]

theorem Ltop_step (m : ℕ) :
    Ltop L m = coeff (m+1) (L*(1+X)^m) + (if m=0 then 1 else 0) := by
  rw [Ltop, even_Lprod L hL, map_add, show 2*m+2=2*(m+1) by omega,
    square_even, square_even, mul_assoc X, coeff_succ_X_mul, G_high]

theorem Ltop_adj (m : ℕ) :
    coeff (2*m+3) (L*(1+X)^(2*m+1)) = Ltop L m := by
  rw [pow_succ, ← mul_assoc, mul_add, mul_one, map_add, coeff_succ_mul_X,
    show 2*m+3=2*(m+1)+1 by omega, odd_Lprod L hL, zero_add]
  rfl

theorem Ltop_zero : Ltop L 0 = 1 := by
  rw [Ltop_step L hL, odd_Lprod L hL 0 0]
  simp

theorem Ltop_even (m : ℕ) (hm : m ≠ 0) : Ltop L (2*m) = 0 := by
  rw [Ltop_step L hL, odd_Lprod L hL, if_neg (by omega), add_zero]

theorem Ltop_odd (m : ℕ) : Ltop L (2*m+1) = Ltop L m := by
  rw [Ltop_step L hL, if_neg (by omega), add_zero, pow_succ, ← mul_assoc, mul_add,
    mul_one, map_add, coeff_succ_mul_X, odd_Lprod L hL, add_zero]
  rfl

theorem Ltop_iff (m : ℕ) : Ltop L m = 1 ↔ ∃ a : ℕ, m+1 = 2^a := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m=0
    · subst m
      exact iff_of_true (Ltop_zero L hL) ⟨0,rfl⟩
    rcases Nat.even_or_odd m with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [show m=2*k by omega, Ltop_even L hL k (by omega)]
      constructor
      · intro hz; exact (zero_ne_one hz).elim
      · rintro ⟨a,ha⟩
        cases a with
        | zero => rw [pow_zero] at ha; omega
        | succ a => rw [pow_succ] at ha; omega
    · rw [show m=2*k+1 by omega, Ltop_odd L hL, ih k (by omega)]
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨a+1, by rw [pow_succ]; omega⟩
      · rintro ⟨a,ha⟩
        cases a with
        | zero => rw [pow_zero] at ha; omega
        | succ a => rw [pow_succ] at ha; exact ⟨a,by omega⟩
end
end
end Trin
namespace Trin
noncomputable section
open PowerSeries
section
variable {R : Type*} [CommRing R] (y : R) (d : R⟦X⟧)
  (hd : (1 - C y*X^2)*d = 1)
include hd

theorem geom_even (m : ℕ) : coeff (2*m) d = y^m := by
  have hd' : d = 1 + C y*(X*(X*d)) := by linear_combination hd
  induction m with
  | zero =>
    have hi := congrArg (coeff 0) hd'
    simpa using hi
  | succ m ih =>
    have hi := congrArg (coeff (2*m+2)) hd'
    rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_C_mul, coeff_succ_X_mul,
      coeff_succ_X_mul, ih, ← pow_succ'] at hi
    rw [show 2*(m+1) = 2*m+2 by omega]
    exact hi

theorem geom_odd (m : ℕ) : coeff (2*m+1) d = 0 := by
  have hd' : d = 1 + C y*(X*(X*d)) := by linear_combination hd
  induction m with
  | zero =>
    have hi := congrArg (coeff 1) hd'
    simpa [coeff_succ_X_mul, coeff_one] using hi
  | succ m ih =>
    have hi := congrArg (coeff (2*m+1+2)) hd'
    rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_C_mul, coeff_succ_X_mul,
      coeff_succ_X_mul, ih, mul_zero] at hi
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega]
    exact hi

theorem geom2_even (m : ℕ) : coeff (2*m) (d^2) = ((m:R)+1)*y^m := by
  have hd' : d^2 = d + C y*(X*(X*d^2)) := by linear_combination d*hd
  induction m with
  | zero =>
    have hi := congrArg (coeff 0) hd'
    have he := geom_even y d hd 0
    simpa using hi.trans (by simpa using he : coeff 0 (d+C y*(X*(X*d^2))) = 1)
  | succ m ih =>
    have hi := congrArg (coeff (2*(m+1))) hd'
    rw [map_add, geom_even y d hd, coeff_C_mul, show 2*(m+1)=2*m+2 by omega,
      coeff_succ_X_mul, coeff_succ_X_mul, ih] at hi
    rw [show 2*(m+1) = 2*m+2 by omega, hi]
    push_cast
    ring

theorem geom2_odd (m : ℕ) : coeff (2*m+1) (d^2) = 0 := by
  have hd' : d^2 = d + C y*(X*(X*d^2)) := by linear_combination d*hd
  induction m with
  | zero =>
    have hi := congrArg (coeff (2*0+1)) hd'
    rw [map_add, geom_odd y d hd, coeff_C_mul, coeff_succ_X_mul] at hi
    simpa using hi
  | succ m ih =>
    have hi := congrArg (coeff (2*(m+1)+1)) hd'
    rw [map_add, geom_odd y d hd, coeff_C_mul, show 2*(m+1)+1 = 2*m+1+2 by omega,
      coeff_succ_X_mul, coeff_succ_X_mul, ih, mul_zero, zero_add] at hi
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega]
    exact hi
end

def ratio2 : LaurentSeries BitR := hp BitR (X*(1+X)) ^ 2

theorem den_bit : den16 X (vp BitR) = 1 - C ratio2*X^2 := by
  letI := pChar BitR 2
  unfold den16 ratio2 vp vX
  simp only [map_pow, map_mul, map_add, map_one]
  grind

def lifted {R : Type*} [CommRing R] (l : R⟦X⟧) : P R := C (hp R l)

def residual (L : BitR⟦X⟧) (d : P BitR) :=
  rest16 X (vp BitR) (gp BitR) (lifted L) d

theorem residual_eq (L : BitR⟦X⟧) (d : P BitR) :
    residual L d =
    C (hp BitR (X^2*G BitR^3))*d + C (hp BitR (L*X))*(X*d) +
    C (hp BitR (L*X^2*(1+X)))*(X*(X*d^2)) := by
  simp only [residual, rest16, gp, lifted, vp, vX, map_mul, map_add, map_one, map_pow]
  ring

theorem diag_hp {R : Type*} [CommRing R] {n : ℕ} {Y : P R} {f : R⟦X⟧}
    (h : coeff n Y = hp R f) :
    diag n Y = coeff (2*n+1) f := by
  rw [diag_val, h, show 2*(n:ℤ)+1=↑(2*n+1:ℕ) by omega, hp_cf]

section
variable (L : BitR⟦X⟧) (d : P BitR) (hd : den16 X (vp BitR)*d=1)
include hd

theorem residual_odd (m : ℕ) : diag (2*m+1) (residual L d) = Ltop L m := by
  rw [den_bit] at hd
  have h : coeff (2*m+1) (residual L d) = hp BitR (L*(1+X)^(2*m)*X^(2*m+1)) := by
    rw [residual_eq, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      geom_odd ratio2 d hd, coeff_succ_X_mul, geom_even ratio2 d hd, coeff_succ_X_mul]
    have hz : coeff (2*m) (X*d^2) = 0 := by
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2*(m+1)=2*m+1+1 by omega, coeff_succ_X_mul, geom2_odd ratio2 d hd]
    rw [hz, mul_zero, mul_zero, zero_add, add_zero, ratio2, ← pow_mul, ← map_pow, ← map_mul]
    congr 1
    rw [mul_pow, pow_succ]
    ring
  rw [diag_hp h, show 2*(2*m+1)+1=(2*m+2)+(2*m+1) by omega, coeff_mul_X_pow]
  rfl

theorem residual_zero : diag 0 (residual L d) = 0 := by
  rw [den_bit] at hd
  have h : coeff 0 (residual L d) = hp BitR (X^2*G BitR^3) := by
    have he := geom_even ratio2 d hd 0
    rw [residual_eq, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
    simp only [Nat.mul_zero, pow_zero] at he
    rw [he, mul_one, coeff_zero_X_mul, coeff_zero_X_mul, mul_zero, mul_zero, add_zero, add_zero]
  rw [diag_hp h, coeff_X_pow_mul', if_neg (by decide)]

theorem residual_even_coeff (m : ℕ) :
    coeff (2*m+2) (residual L d) =
    hp BitR ((X^2*G BitR*(1+X)^(2*m) + ((m:BitR⟦X⟧)+1)*(L*(1+X)^(2*m+1))) * X^(2*m+2)) := by
  rw [den_bit] at hd
  rw [residual_eq, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_succ_X_mul, geom_odd ratio2 d hd, mul_zero, add_zero,
    coeff_succ_X_mul, coeff_succ_X_mul, geom2_even ratio2 d hd,
    show 2*m+2=2*(m+1) by omega, geom_even ratio2 d hd]
  have he : X^2*G BitR^3*(X*(1+X))^(2*(m+1)) =
      X^2*G BitR*(1+X)^(2*m)*X^(2*(m+1)) := by
    rw [mul_pow, show 2*(m+1) = 2*m+2 by omega, pow_add (1+X : BitR⟦X⟧)]
    linear_combination X^2*G BitR*(1+X)^(2*m)*X^(2*m+2)*((1+X)*G BitR+1) * G_bit
  unfold ratio2
  rw [← pow_mul, ← pow_mul, ← map_pow, ← map_pow, ← map_mul, he]
  have ht : (↑m + 1 : LaurentSeries BitR) = hp BitR ((m:BitR⟦X⟧)+1) := by
    rw [map_add, map_natCast, map_one]
  rw [ht, ← map_mul, ← map_mul, ← map_add]
  congr 1
  rw [mul_pow X (1+X : BitR⟦X⟧), pow_succ (1+X : BitR⟦X⟧),
    show 2*(m+1) = 2*m+2 by omega, pow_add X (2*m) 2]
  ring
end
end
end Trin
namespace Trin
noncomputable section
open PowerSeries

theorem G_extra (m : ℕ) :
    coeff (2*m+3) (X^2*G BitR*(1+X)^(2*m)) = if m=0 then 1 else 0 := by
  rw [mul_assoc, show 2*m+3=2*m+1+2 by omega, coeff_X_pow_mul]
  cases m with
  | zero =>
    rw [Nat.mul_zero, pow_zero, mul_one, cf_G, tOne, Int.cast_ofNat]
    decide
  | succ m =>
    rw [show 2*(m+1)=2*m+1+1 by omega, pow_succ', ← mul_assoc, mul_comm (G BitR),
      G_bit, one_mul, high_zero _ _ (by omega), if_neg (by omega)]

theorem residue_cancel (L : BitR⟦X⟧) (hL : L=L^2+(X*G BitR)^2) (m : ℕ) :
    (if m=0 then 1 else 0) + ((m:BitR)*Ltop L m + Ltop L m) = 0 := by
  by_cases h : m=0
  · subst m
    rw [Ltop_zero L hL]
    decide
  rw [if_neg h, zero_add]
  rcases Nat.even_or_odd m with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show m=2*k by omega, Ltop_even L hL k (by omega), mul_zero, add_zero]
  · rw [show (m:BitR)=1 by rw [hk]; push_cast; rw [two_mul, CharTwo.add_self_eq_zero, zero_add],
      one_mul, CharTwo.add_self_eq_zero]

theorem residual_even (L : BitR⟦X⟧) (d : P BitR) (hd : den16 X (vp BitR)*d=1)
    (hL : L=L^2+(X*G BitR)^2) (m : ℕ) :
    diag (2*m) (residual L d) = 0 := by
  cases m with
  | zero => exact residual_zero L d hd
  | succ m =>
    rw [show 2*(m+1)=2*m+2 by omega, diag_hp (residual_even_coeff L d hd m),
      show 2*(2*m+2)+1=(2*m+3)+(2*m+2) by omega, coeff_mul_X_pow, map_add,
      G_extra, add_mul (m:BitR⟦X⟧), one_mul, map_add, coeff_natCast_mul, Ltop_adj L hL]
    exact residue_cancel L hL m

theorem residual_iff (L : BitR⟦X⟧) (d : P BitR) (hd : den16 X (vp BitR)*d=1)
    (hL : L=L^2+(X*G BitR)^2) (n : ℕ) :
    diag n (residual L d) = 1 ↔ ∃ a : ℕ, 0 < a ∧ n+1 = 2^a := by
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [show n=2*m by omega, residual_even L d hd hL]
    constructor
    · intro h; exact (zero_ne_one h).elim
    · rintro ⟨a,ha,h⟩
      obtain _ | a := a
      · omega
      rw [pow_succ] at h
      omega
  · rw [show n=2*m+1 by omega, residual_odd L d hd, Ltop_iff L hL]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a+1, by omega, by rw [pow_succ]; omega⟩
    · rintro ⟨a,ha,h⟩
      obtain _ | a := a
      · omega
      rw [pow_succ] at h
      exact ⟨a,by omega⟩
end
end Trin
namespace Trin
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
theorem across_L (L : ℤ⟦X⟧) :
    across f (lifted (reduceL R L)) = lifted (reduceL S' L) := by
  have ht : PowerSeries.map f (reduceL R L) = reduceL S' L := by
    ext n
    rw [reduceL, reduceL, coeff_map, coeff_map, coeff_map,
      Int.coe_castRingHom, Int.coe_castRingHom, map_intCast]
  simp only [across, lifted, map_C, hmap_hp, ht]
theorem gp_L (L : ℤ⟦X⟧) (hl : (1+X)*G ℤ=1+2*L) :
    (1+vp R)*gp R=1+2*lifted (reduceL R L) := by
  have h := congrArg (fun z => (C (hp R z) : P R)) (reduceL_eq (R:=R) L hl)
  simp only [map_mul, map_add, map_ofNat, map_one] at h
  exact h
end

def red2 : R16 →+* BitR := ZMod.castHom (by decide : 2 ∣ 16) BitR

theorem parity16_aux (a t b : R16) (h : (2*a+1)*t=8*b) :
    t = 8 ↔ red2 b = 1 := by
  have h1 : ∀ x y : R16, (2*x+1)*y=8 ↔ y=8 := by decide
  have h2 : ∀ y : R16, 8*y=8 ↔ red2 y=1 := by decide
  rw [← h1 a t, h, h2]

theorem parity16 (w a b c : P R16)
    (hw : j (vp R16)*w = 1) (ha : (1+p1 (vp R16)*X)*a=1)
    (hb : (1+p2 (vp R16)*X)*b=1) (hc : (1+p3 (vp R16)*w^2*X)*c=1)
    (n : ℕ) : diag n (ans w a b c) = 8 ↔ ∃ k : ℕ, 0 < k ∧ n+1=2^k := by
  letI := pChar R16 16
  obtain ⟨L,hL⟩ := half_H
  obtain ⟨d,hd,h⟩ := diag16 w a b c _ hw ha hb hc (gp_L L hL) n
  have ht : den16 X (vp BitR)*across red2 d = 1 := by
    have h' := congrArg (across red2) hd
    simpa only [den16, map_mul, map_add, map_one, map_pow, map_ofNat, across_X, across_vp] using h'
  rw [parity16_aux _ _ _ h, across_diag, map_mul, across_F, F_bit, one_mul]
  have hm : across red2 (rest16 X (vp R16) (gp R16) (lifted (reduceL R16 L)) d) =
      residual (reduceL BitR L) (across red2 d) := by
    simp only [rest16, residual, map_add, map_mul, map_pow, map_one, across_X, across_vp,
      across_gp, across_L]
  rw [hm, residual_iff _ _ ht (L_square L hL)]

theorem parity_map {R : Type*} [CommRing R] (f : R →+* R16) (w a b c : P R)
    (hw : j (vp R)*w = 1) (ha : (1+p1 (vp R)*X)*a=1)
    (hb : (1+p2 (vp R)*X)*b=1) (hc : (1+p3 (vp R)*w^2*X)*c=1)
    (n : ℕ) : f (diag n (ans w a b c)) = 8 ↔ ∃ k : ℕ, 0 < k ∧ n+1=2^k := by
  have tw := congrArg (across f) hw
  have ta := congrArg (across f) ha
  have tb := congrArg (across f) hb
  have tc := congrArg (across f) hc
  rw [across_diag]
  simp only [ans, U, j, p1, p2, p3, B, f0, l1, l2, l3, map_one, map_ofNat, map_add,
    map_mul, map_pow, map_sub, map_neg, across_X, across_vp, across_gp, across_F] at tw ta tb tc ⊢
  exact parity16 (across f w) (across f a) (across f b) (across f c) tw ta tb tc n
end
end Trin

namespace Trin
open Arxiv.«2603.29973»

theorem eight_odd (z : ℤ) : 8*(z:R16)=8 ↔ Odd z := by
  have ht : 8*(z:R16)-8 = ((8*(z-1):ℤ):R16) := by push_cast; ring
  rw [← sub_eq_zero, ht, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, Int.odd_iff]
  omega

theorem cancel16 (d : ℕ) (hd : d ≠ 0) (z : ℤ) (t : ZMod (16*d))
    (h : (d:ZMod (16*d))*t = 8*((d:ZMod (16*d))*(z:ZMod (16*d)))) :
    ZMod.castHom (dvd_mul_right 16 d) R16 t = 8*(z:R16) := by
  let a : ℤ := ZMod.cast t
  have ha : (a : ZMod (16*d)) = t := ZMod.intCast_zmod_cast _
  have hh : (((d:ℤ)*(a-8*z):ℤ) : ZMod (16*d)) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ha]
    linear_combination h
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (16:ℤ)] at hv
  have h0 := (mul_dvd_mul_iff_left (show (d:ℤ) ≠ 0 by omega)).mp hv
  have ht : ((a-8*z:ℤ):R16) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    simpa using h0
  rw [← ha, map_intCast]
  rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at ht
  exact sub_eq_zero.mp ht

theorem quotient_parity (n : ℕ) (z : ℤ) (hz : S (n+1) = D (n+1)*z) :
    Odd z ↔ ∃ a : ℕ, 0 < a ∧ n+1 = 2^a := by
  let d := 2*(n+1)*(n+1).centralBinom
  have hd : d ≠ 0 := by
    have := Nat.centralBinom_pos (n+1)
    unfold d
    positivity
  have hD : D (n+1) = (d:ℤ) := by
    simp only [D, d, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨w,a,b,c,hw,ha,hb,hc,h⟩ := existence n
    (j_unit (show 16*d ≠ 0 by positivity))
  have h' : (d:ZMod (16*d))*diag n (ans w a b c) = 8*((d:ZMod (16*d))*(z:ZMod (16*d))) := by
    rw [hz, hD, Int.cast_mul, Int.cast_natCast] at h
    simpa only [d,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using h
  rw [← eight_odd, ← cancel16 d hd z _ h']
  exact parity_map _ w a b c hw ha hb hc n

theorem sun_parity_proved (n : ℕ) (hn : 0 < n) : ∃ z : ℤ, 0 < z ∧
    (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9))) =
    (2 * n * Nat.centralBinom n : ℤ) * z ∧
    (Odd z ↔ ∃ a : ℕ, 0 < a ∧ n = 2 ^ a) := by
  obtain _ | n := n
  · omega
  obtain ⟨z,hpos,hz⟩ := integrality_two_proved (n+1) hn
  exact ⟨z,hpos,hz,quotient_parity n z hz⟩

end Trin

end SunTrinomialProofs.Conj2_3_i
