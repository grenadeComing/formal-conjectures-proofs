module

public import FormalConjecturesProofs.SunTrinomial.Defs

/-! Formal Lean 4 proof of Conjecture 2.11(i) from Zhi-Wei Sun, `arXiv:2603.29973v3`. -/

@[expose] public section

namespace SunTrinomialProofs.Conj2_11_i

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


end
end Trin
                                       
open Trin
open Arxiv.«2603.29973» Finset
namespace Eleven

noncomputable def S (n : ℕ) : ℤ :=
  ∑ k ∈ range n, (76 * k + 35) * 2700 ^ (n - 1 - k) *
      ((Nat.centralBinom k : ℤ) * T k 31 (-32) * T (2 * k) 7 1)

theorem stepS (n : ℕ) :
    S (n+1) = 2700 * S n +
      (76 * n + 35) * (((n.centralBinom:ℤ) * T n 31 (-32) * T (2*n) 7 1)) := by
  unfold S
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have h : n + 1 - 1 - k = n - 1 - k + 1 := by
      have := mem_range.mp hk
      omega
    rw [h, pow_add]
    ring
  · simp


end Eleven
open Trin
namespace Eleven
variable {R : Type*} [CommRing R]

def A (x : R) := 1-62*x+1089*x^2
def B (v : R) := 1-14*v+45*v^2
def e (x : R) := -31*x+1089*x^2
def g (v : R) := -7*v+45*v^2
def cu (x v : R) := (4-2700*v^2*x)*(A x-2*e x)-2700*v^2*x*A x
def cv (x v : R) := (g v-B v)*A x+2*e x*B v
def op (x v U Ux V Vx Vv : R) :=
  cu x v * U + 2*(4-2700*v^2*x)*A x * Ux + cv x v * V + B v*A x*(Vv-2*Vx)

end Eleven
open Trin
open PowerSeries Arxiv.«2603.29973»
namespace Eleven
noncomputable section
variable {R : Type*} [CommRing R]

def F (R : Type*) [CommRing R] : R⟦X⟧ := mk fun n => (T n 31 (-32) : R)
def G (R : Type*) [CommRing R] : R⟦X⟧ := mk fun n => (T n 7 1 : R)

theorem cf_F (n : ℕ) : coeff n (F R) = (T n 31 (-32):R) := coeff_mk _ _
theorem cf_G (n : ℕ) : coeff n (G R) = (T n 7 1:R) := coeff_mk _ _


theorem rd_F : A X * rd R (F R) = -e X * F R := by
  have t := solveTR (F R) 31 1089 (by simp [cf_F]) (by
    intro n
    have h := congrArg (Int.cast (R:=R)) (recT n 31 (-32))
    push_cast at h
    simp only [cf_F]
    linear_combination h)
  simp only [map_mul, map_one, map_ofNat] at t
  unfold A e
  linear_combination t

theorem rd_G : rd R (B X * G R) = g X * G R := by
  have t := solveTR (G R) 7 45 (by simp [cf_G]) (by
    intro n
    have h := congrArg (Int.cast (R:=R)) (recT n 7 1)
    push_cast at h
    simp only [cf_G]
    linear_combination h)
  simp only [map_mul, map_ofNat] at t
  simp only [B, g, Euler.mul, Euler.add, Euler.sub, Euler.pow, Euler.num, Euler.one, rd_X]
  norm_num
  linear_combination t
end
end Eleven
namespace Eleven
noncomputable section
open PowerSeries Arxiv.«2603.29973»
variable {R : Type*} [CommRing R]
def gp (R : Type*) [CommRing R] : P R := C (hp R (G R))
theorem diag_src (n : ℕ) :
    diag n (vp R * (F (LaurentSeries R)*gp R)) =
    (T n 31 (-32):R)*(T (2*n) 7 1:R) := by
  rw [vp, gp, diag_val, coeff_C_mul, coeff_mul_C, cf_F, vx_single,
      HahnSeries.coeff_single_mul, add_sub_cancel_right, one_mul,
      show 2*(n:ℤ) = ↑(2*n:ℕ) by push_cast; rfl]
  rw [hi_mul, hp_cf, cf_G]

theorem diag_src_full (n : ℕ) :
    diag n (vp R * ((35*F (LaurentSeries R)+76*rd _ (F _))*gp R)) =
    (76*n+35)*((T n 31 (-32):R)*(T (2*n) 7 1:R)) := by
  let Y := F (LaurentSeries R)
  have hd : rd _ (vp R * (Y*gp R)) = vp R*(rd _ Y * gp R) := by
    simp only [Euler.mul, vp, gp, rd_C, zero_mul, mul_zero, zero_add, add_zero]
  change diag n (vp R * ((35*Y+76*rd _ Y)*gp R)) = _
  rw [show vp R * ((35*Y+76*rd _ Y)*gp R) =
      35*(vp R * (Y*gp R)) + 76*rd _ (vp R*(Y*gp R)) by rw [hd]; ring,
      map_add, diag_num, diag_num, diag_D]
  unfold Y
  rw [diag_src]
  ring
end
end Eleven
namespace Eleven
noncomputable section
open PowerSeries Arxiv.«2603.29973»
variable {R : Type*} [CommRing R]

                                                                                          
def equation (Y Z : P R) : Prop :=
    (4-2700*vp R^2*X)*(Y+2*rd _ Y) - 2700*vp R^2*X*Y +
      (liftEu (ld R) Z-2*rd _ Z-Z) =
      8*vp R*((35*F _+76*rd _ (F _))*gp R)

theorem diag_rec (Y Z : P R) (h : equation Y Z) (n : ℕ) :
    4*(2*n+1)*diag n Y -
      2700*diag n (vp R*(vp R*(X*(2*Y+2*rd _ Y)))) =
      8*((76*n+35)*((T n 31 (-32):R)*(T (2*n) 7 1:R))) := by
  have e1 : 4*(Y+2*rd _ Y)-2700*(vp R*(vp R*(X*(2*Y+2*rd _ Y))))+
      (liftEu (ld R) Z-2*rd _ Z-Z) =
      8*(vp R*((35*F _+76*rd _ (F _))*gp R)) := by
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
    simp only [Nat.centralBinom_zero, Nat.cast_one, Nat.cast_zero, Int.cast_zero, Nat.mul_zero] at *
    linear_combination q
  | succ n ih =>
    have q := diag_rec Y Z h (n+1)
    rw [stepS]
    push_cast
    rw [mul_assoc (2:R), show (n:R)+1 = ↑(n+1:ℕ) by push_cast; rfl, t]
    rw [diag_shift, map_add, diag_num, diag_num, diag_D] at q
    push_cast at ih q ⊢
    linear_combination ((n+1).centralBinom:R)*q + 2700*ih
end
end Eleven
namespace Eleven
variable {R : Type*} [CommRing R]

theorem differential (D E : Euler R) (x v F G U V : R)
    (df : A x * D F = -e x * F) (ef : E F = 0) (dg : D G = 0)
    (eg : E (B v*G) = g v * G) (db : D (B v) = 0) (unit : IsUnit (A x))
    (h : op x v U (D U) V (D V) (E V) = 8*v*(35*A x-76*e x)) :
    (4-2700*v^2*x)*(F*G*U+2*D (F*G*U)) - 2700*v^2*x*(F*G*U) +
      (E (F*(B v*G)*V)-2*D (F*(B v*G)*V)-F*(B v*G)*V) =
      8*v*((35*F+76*D F)*G) := by
  apply unit.mul_right_cancel
  rw [D.mul, D.mul F, dg, E.mul, E.mul F, ef, eg, D.mul _ V, D.mul F, D.mul (B v), db, dg]
  unfold op cu cv at h
  linear_combination F*G*h + (2*(4-2700*v^2*x)*G*U-2*B v*G*V-8*v*76*G)*df

end Eleven
namespace Eleven
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

theorem deriv_gp : liftEu (ld R) (B (vp R)*gp R) = g (vp R)*gp R := by
  have h := congrArg (fun z => (C (hp R z) : P R)) (rd_G (R:=R))
  rw [← vd, ← lift_C] at h
  simp only [B, g, map_mul, map_sub, map_add, map_ofNat, map_pow, map_neg, map_one] at h
  exact h

theorem fixed_F : liftEu (ld R) (F (LaurentSeries R)) = 0 := by
  ext n : 1
  rw [lift_cf, cf_F, 
    show (ld R).toAddMonoidHom (Arxiv.«2603.29973».T n 31 (-32) : LaurentSeries R) = 0 by
      rw [← zsmul_one, map_zsmul, show (ld R).toAddMonoidHom 1 = 0 from (ld R).one, smul_zero], map_zero]


end
end Eleven
open Trin PowerSeries Arxiv.«2603.29973»
namespace Eleven
noncomputable section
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


                                                                              
theorem condOdd (hd : ∀ n : ℕ, denom n ∣ S (n+1)) (n : ℕ) :
    ∃ z : ℤ, S (n+1) = denom n*z ∧ Odd z := by
  obtain ⟨z,hz⟩ := hd n
  refine ⟨z,hz,?_⟩
  cases n with
  | zero =>
    rw [stepS, show S 0 = 0 by simp [S]] at hz
    norm_num [denom] at hz
    rw [← hz]
    decide
  | succ n =>
    obtain ⟨w,hw⟩ := hd n
    let k := n+1
    let u : ℤ := 1350*k*w + (76*k+35)*T k 31 (-32)*T (2*k) 7 1
    have ht : ((k:ℤ))*k.centralBinom = 2*denom n := by
      unfold k denom
      rw [← mul_assoc]
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have he : S (k+1) = (k.centralBinom:ℤ)*u := by
      rw [stepS]
      unfold u
      change S k = denom n*w at hw
      linear_combination 2700*hw - 1350*w*ht
    have hu : u = (2*(k:ℤ)+1)*z := by
      apply mul_left_cancel₀ (show (k.centralBinom:ℤ) ≠ 0 by exact_mod_cast (Nat.centralBinom_pos k).ne')
      rw [← he, hz, denom]
      unfold k
      ring
    have hb : (u:Bit) = 1 := by
      unfold u
      push_cast
      rw [T_bit 31 (-32) (by decide), T_bit 7 1 (by decide)]
      grind
    rw [hu] at hb
    push_cast at hb
    have hw' : (z:Bit)=1 := by grind
    have hdw : 2 ∣ z-1 := by
      have hh : ((z-1:ℤ):Bit)=0 := by simp [hw']
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (z-1) 2).mp hh
    obtain ⟨a,ha⟩ := hdw
    exact ⟨a, by omega⟩

theorem reduction (hd : ∀ n : ℕ, 0 < n → 3*denom n ∣ S (n+1)) :
    ∀ (n : ℕ), 1 < n → ∃ z : ℤ,
    (∑ k ∈ Finset.range n, (76 * k + 35 : ℤ) * 2700 ^ (n - 1 - k) *
      ((Nat.centralBinom k : ℤ) * T k 31 (-32) * T (2 * k) 7 1)) =
    (3 * n * Nat.choose (2 * n - 1) (n - 1) : ℤ) * z ∧ Odd z := by
  rintro (_|n) hn
  · omega
  have h : ∀ m : ℕ, denom m ∣ S (m+1) := by
    intro m
    by_cases hm : m=0
    · simp [hm,denom]
    · exact dvd_trans (dvd_mul_left _ 3) (hd m (by omega))
  obtain ⟨z,hz⟩ := hd n (by omega)
  refine ⟨z, ?_, ?_⟩
  · rw [mul_assoc (3:ℤ), denom_eq]
    exact hz
  · obtain ⟨w,hw,hw'⟩ := condOdd h n
    have hh : w = 3*z := by
      apply mul_left_cancel₀ (show denom n ≠ 0 by unfold denom; have := Nat.centralBinom_pos n; positivity)
      rw [← hw, hz]
      ring
    rw [hh] at hw'
    exact (Int.odd_mul.mp hw').2
end Eleven
namespace Eleven
open Polynomial Arxiv.«2603.29973»
abbrev Tri := ZMod 3

theorem triCast (n : ℕ) (b c : ℤ) (hb : (b:Tri)=1) (hc : (c:Tri)=1) :
    (T n b c : Tri) = ((Polynomial.X^2+Polynomial.X+1:Tri[X])^n).coeff n := by
  let f := Int.castRingHom Tri
  change f (((Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c:ℤ[X])^n).coeff n) = _
  rw [← Polynomial.coeff_map]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, f, Int.coe_castRingHom, hb, hc, map_one, one_mul]

theorem triThree (n : ℕ) (b c : ℤ) (hb : (b:Tri)=1) (hc : (c:Tri)=1) :
    (T (3*n) b c : Tri) = (T n b c : Tri) := by
  rw [triCast _ _ _ hb hc, triCast _ _ _ hb hc]
  let f : Tri[X] := Polynomial.X^2 + Polynomial.X + 1
  have h : f^3 = Polynomial.expand Tri 3 f := by
    simp only [f, map_add, map_pow, Polynomial.expand_X, map_one]
    grind
  rw [pow_mul, show (Polynomial.X^2+Polynomial.X+1:Tri[X])^3 = Polynomial.expand Tri 3 f from h, ← map_pow, mul_comm 3 n]
  exact Polynomial.coeff_expand_mul (by decide : 0 < 3) _ _

theorem triTwo (n : ℕ) (b c : ℤ) (hb : (b:Tri)=1) (hc : (c:Tri)=1) :
    (T (3*n+2) b c : Tri) = 0 := by
  have h := congrArg (Int.cast (R:=Tri)) (Trin.recT (3*n) b c)
  push_cast at h
  rw [hb,hc] at h
  grind

                                                                              
theorem triZero (n : ℕ) (hn : 0 < n) :
    (T n 31 (-32) : Tri) * (T (2*n) 7 1 : Tri) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let m := n/3
    have hm : m < n := by unfold m; omega
    have hh : n=3*m ∨ n=3*m+1 ∨ n=3*m+2 := by unfold m; omega
    rcases hh with h|h|h
    · rw [h, mul_left_comm 2 3 m, triThree m 31 (-32) (by decide) (by decide),
        triThree (2*m) 7 1 (by decide) (by decide)]
      exact ih m hm (by omega)
    · rw [show 2*n = 3*(2*m)+2 by omega, triTwo (2*m) 7 1 (by decide) (by decide), mul_zero]
    · rw [h, triTwo m 31 (-32) (by decide) (by decide), zero_mul]

end Eleven
open Trin PowerSeries Arxiv.«2603.29973»
namespace Eleven
noncomputable section
variable {R : Type*} [CommRing R]

theorem combine (D E : Euler R) (x v u z d w : R)
    (h : (op x v u (D u) z (D z) (E z) - 8*v*(35*A x-76*e x)*d)*d =
        A x*(2*(4-2700*v^2*x)*u*D d+B v*z*(E d-2*D d)))
    (hw : d*w = 1) :
    op x v (u*w) (D (u*w)) (z*w) (D (z*w)) (E (z*w)) = 8*v*(35*A x-76*e x) := by
  rw [D.mul _ w, D.mul _ w, E.mul _ w, D.inv hw, E.inv hw]
  unfold op at *
  linear_combination w^2*h +
    ((8*v*(35*A x-76*e x))*(d*w+1)-
      (cu x v * u + 2*(4-2700*v^2*x)*A x * D u +
        cv x v * z + B v*A x*(E z-2*D z))*w)*hw

theorem viaOp (U V : P R)
    (h : op X (vp R) U (rd _ U) V (rd _ V) (liftEu (ld R) V) =
      8*vp R*(35*A X-76*e X)) (n : ℕ) :
    (denom n : R) * (4*diag n (F _ * gp R * U)) = 8*(S (n+1):R) := by
  have dv : rd _ (vp R) = 0 := rd_C _
  have he : equation (F _ * gp R * U) (F _ * (B (vp R)*gp R) * V) := by
    apply differential (rd _) (liftEu (ld R)) X (vp R) _ _ _ _ rd_F fixed_F (rd_C _) deriv_gp _ _ h
    · simp only [B, Euler.add, Euler.sub, Euler.mul, Euler.num, Euler.one, Euler.pow, dv]
      ring
    · exact isUnit_iff_constantCoeff.mpr (by simp [A])
  have ht := transfer _ _ he n
  have t : ((n:R)+1)*↑(n+1).centralBinom = 2*(2*n+1)*↑n.centralBinom := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (Nat.cast (R:=R)) (Nat.succ_mul_centralBinom_succ n)
  rw [mul_assoc (2:R), t] at ht
  unfold denom
  push_cast
  linear_combination ht

theorem inv_poly (d : P R) (h : ∃ f : R⟦X⟧, constantCoeff d = hp R f ∧ IsUnit (constantCoeff f)) :
    IsUnit d := by
  obtain ⟨f,hf,hu⟩ := h
  rw [isUnit_iff_constantCoeff, hf]
  exact (isUnit_iff_constantCoeff.mpr hu).map (hp R)

end
end Eleven
namespace Eleven
noncomputable section

                                                                              
theorem clear_away (a d s : ℤ) (ha : a ≠ 0)
    (h : (d : Localization.Away a) ∣ (s : Localization.Away a)) :
    ∃ k : ℕ, d ∣ a^k*s := by
  obtain ⟨z,hz⟩ := h
  have alg (t : ℤ) : algebraMap ℤ (Localization.Away a) t = (t:Localization.Away a) := by
    simpa using map_intCast (algebraMap ℤ (Localization.Away a)) t
  obtain ⟨⟨b,⟨r,hr⟩⟩,hb⟩ := IsLocalization.surj (Submonoid.powers a) z
  obtain ⟨k,rfl⟩ := hr
  refine ⟨k,b,?_⟩
  apply IsLocalization.injective (Localization.Away a) (show Submonoid.powers a ≤ nonZeroDivisors ℤ from ?_)
  · simp only [map_mul, map_pow, alg] at hb ⊢
    push_cast at hb ⊢
    rw [hz]
    linear_combination (d : Localization.Away a)*hb
  · rintro x ⟨m,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ ha)

theorem clear_three (a d s : ℤ) (ha : a ≠ 0) (f : Localization.Away a →+* ZMod 3)
    (z : Localization.Away a) (hz : (s : Localization.Away a) = (d : Localization.Away a)*z)
    (hz0 : f z = 0) :
    ∃ k : ℕ, 3*d ∣ a^k*s := by
  have alg (t : ℤ) : algebraMap ℤ (Localization.Away a) t = (t:Localization.Away a) := by
    simpa using map_intCast (algebraMap ℤ (Localization.Away a)) t
  obtain ⟨⟨b,⟨r,hr⟩⟩,hb⟩ := IsLocalization.surj (Submonoid.powers a) z
  obtain ⟨k,rfl⟩ := hr
  have h : (b : ZMod 3) = 0 := by
    have ht := congrArg f hb
    simp only [alg, map_mul, map_intCast, hz0, zero_mul] at ht
    exact ht.symm
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp h
  refine ⟨k,w,?_⟩
  apply IsLocalization.injective (Localization.Away a) (show Submonoid.powers a ≤ nonZeroDivisors ℤ from ?_)
  · rw [hw] at hb
    simp only [map_mul, map_pow, map_ofNat, alg] at hb ⊢
    push_cast at hb ⊢
    rw [hz]
    linear_combination (d : Localization.Away a)*hb
  · rintro x ⟨m,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ ha)

                                                                                                    
theorem merge (d s : ℤ)
    (ha : ∃ k : ℕ, d ∣ (-108:ℤ)^k*(8*s))
    (hb : ∃ k : ℕ, 3*d ∣ (-2420:ℤ)^k*(8*s)) :
    ∃ k : ℕ, 3*d ∣ 2^k*s := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨m,hm⟩ := hb
  have h1 : 3*d ∣ 3*(-27:ℤ)^k * (2^(2*k+2*m+3)*s) := by
    convert dvd_mul_of_dvd_right (mul_dvd_mul_left 3 hk) ((2:ℤ)^(2*m)) using 1
    rw [show (-108:ℤ) = (-27)*2^2 by decide, mul_pow, pow_add, pow_add, pow_mul, pow_mul]
    ring
  have h2 : 3*d ∣ (-605:ℤ)^m * (2^(2*k+2*m+3)*s) := by
    convert dvd_mul_of_dvd_right hm ((2:ℤ)^(2*k)) using 1
    rw [show (-2420:ℤ) = (-605)*2^2 by decide, mul_pow, pow_add, pow_add, pow_mul, pow_mul]
    ring
  have hc : IsCoprime (3*(-27:ℤ)^k) ((-605:ℤ)^m) := by
    apply IsCoprime.pow_right
    apply IsCoprime.mul_left
    · exact ⟨202,1,by norm_num⟩
    · apply IsCoprime.pow_left
      exact ⟨112,-5,by norm_num⟩
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨2*k+2*m+3,?_⟩
  convert dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b) using 1
  linear_combination -(2^(2*k+2*m+3)*s)*hab
end
end Eleven
open Arxiv.«2603.29973» Trin
namespace Eleven

                                                                                   
theorem remove_pow (h : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 3 * denom n ∣ 2^k * S (n+1)) :
    ∀ n : ℕ, 0 < n → 3 * denom n ∣ S (n+1) := by
  have aux : ∀ n : ℕ, denom n ∣ S (n+1) ∧ (0 < n → 3 * denom n ∣ S (n+1)) := by
    intro n
    induction n with
    | zero => simp [denom]
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih.1
      let k := n+1
      let u : ℤ := 1350*k*z + (76*k+35)*T k 31 (-32)*T (2*k) 7 1
      have ht : ((k:ℤ))*k.centralBinom = 2*denom n := by
        unfold k denom
        rw [← mul_assoc]
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      have he : S (k+1) = (k.centralBinom:ℤ)*u := by
        rw [stepS]
        unfold u
        change S k = denom n*z at hz
        linear_combination 2700*hz - 1350*z*ht
      obtain ⟨m,hm⟩ := h k (by unfold k; omega)
      have hp : IsCoprime (3*(2*(k:ℤ)+1)) ((2:ℤ)^m) := by
        apply IsCoprime.pow_right
        exact ⟨1, -(3*(k:ℤ)+1), by ring⟩
      have hf : 3*(2*(k:ℤ)+1) ∣ u := by
        apply hp.dvd_of_dvd_mul_left
        apply (mul_dvd_mul_iff_left (show (k.centralBinom:ℤ) ≠ 0 by exact_mod_cast (Nat.centralBinom_pos k).ne')).mp
        rw [he, denom, ← mul_assoc, mul_comm _ (k.centralBinom:ℤ), mul_left_comm ((2:ℤ)^m)] at hm
        exact hm
      have hd : 3*denom k ∣ S (k+1) := by
        rw [he,denom, ← mul_assoc, mul_comm _ (k.centralBinom:ℤ)]
        exact mul_dvd_mul_left _ hf
      exact ⟨dvd_trans (dvd_mul_left _ 3) hd,fun _ => hd⟩
  exact fun n => (aux n).2
end Eleven
namespace Eleven
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

theorem mapG {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f (G R) = G S := by
  ext n
  rw [coeff_map, cf_G, cf_G, map_intCast]

theorem mapF {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f (F R) = F S := by
  ext n
  rw [coeff_map, cf_F, cf_F, map_intCast]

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


end
end Eleven
namespace Eleven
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
end Eleven
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384
open Trin PowerSeries
namespace Eleven
variable {R : Type*} [CommRing R]
                                                                                                                                                 
def denA (x v : R) :=
    (-108 - 18900*v - 631800*v^2 + 16767000*v^3 - 114817500*v^4 + 246037500*v^5) +
    (-352340 + 8004060*v - 3601800*v^2 - 1035666000*v^3 + 9854257500*v^4 - 48961462500*v^5 + 177147000000*v^6 - 332150625000*v^7)*x +
    (12006225 - 263000925*v + 2287961100*v^2 - 30299305500*v^3 + 481410641250*v^4 - 4188583406250*v^5 + 20365754062500*v^6 - 57295982812500*v^7 + 69128848828125*v^8 + 28025208984375*v^9)*x^2 +
    (444720375 - 17667527625*v + 248742029250*v^2 - 1057573786500*v^3 - 9301300976250*v^4 + 142746815868750*v^5 - 823595769000000*v^6 + 2613748626562500*v^7 - 4818882786328125*v^8 + 6193571185546875*v^9 - 7566806425781250*v^10)*x^3

def nuA (x v : R) :=
    (-6689 - 1131312*v + 45583695*v^2 - 747646200*v^3 + 6211900125*v^4 - 25380135000*v^5 + 40042603125*v^6) +
    (5468595 - 106709880*v - 1754135775*v^2 + 72555895800*v^3 - 898530134625*v^4 + 5692782870000*v^5 - 20960119153125*v^6 + 46663472250000*v^7 - 52064610468750*v^8)*x +
    (-566067645 + 20113991370*v - 231766876935*v^2 + 237292529400*v^3 + 17565405082875*v^4 - 179131215892500*v^5 + 889537161009375*v^6 - 2585859045750000*v^7 + 4284660024843750*v^8 - 4191325699218750*v^9 + 4371932601562500*v^10)*x^2 +
    (16454653875 - 634171254750*v + 9683102545875*v^2 - 71618445459000*v^3 + 214675709774625*v^4 + 445321592842500*v^5 - 5754235553859375*v^6 + 17383612257000000*v^7 - 13624486486875000*v^8 - 17633461492968750*v^9)*x^3

def nvA (x v : R) :=
    (-26756 - 1696860*v + 75454200*v^2 - 1054863000*v^3 + 6289447500*v^4 - 13696087500*v^5) +
    (21874380 - 400264020*v - 4638762000*v^2 + 158288013000*v^3 - 1422200632500*v^4 + 5979941437500*v^5 - 13687066125000*v^6 + 17493266250000*v^7)*x +
    (-2264270580 + 60352734420*v - 331720903800*v^2 - 4546111311000*v^3 + 74109493012500*v^4 - 462283877362500*v^5 + 1602048577500000*v^6 - 3038292483750000*v^7 + 2270249521875000*v^8 - 971540578125000*v^9)*x^2 +
    (65818615500 - 1957578232500*v + 19046675340000*v^2 - 20010235707000*v^3 - 986433452167500*v^4 + 8708811010312500*v^5 - 36646451557875000*v^6 + 90072163620000000*v^7 - 159058630546875000*v^8 + 281223630421875000*v^9 - 262315956093750000*v^10)*x^3


theorem crossA (D E : Euler R) (x v : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v) :
    (op x v (nuA x v) (D (nuA x v)) (nvA x v) (D (nvA x v)) (E (nvA x v))
      - 8*v*(35*A x-76*e x)*denA x v) * denA x v =
    A x * (2*(4-2700*v^2*x)*(nuA x v)*D (denA x v) +
      B v*nvA x v*(E (denA x v)-2*D (denA x v))) := by
  simp only [denA, nuA, nvA, Euler.mul, Euler.add, Euler.sub, Euler.pow, Euler.num,
    Euler.one, Euler.neg, dx, ex, dv, ev]
  norm_num
  unfold op cu cv A e B g
  grind -linarith

def denB (x v : R) :=
    (-2420 - 394020*v - 9069300*v^2 + 535693500*v^3 - 7565197500*v^4 + 47977312500*v^5 - 143931937500*v^6 + 166075312500*v^7) +
    (-7958412 + 263112300*v - 3084374700*v^2 - 12082081500*v^3 + 723720217500*v^4 - 8409643762500*v^5 + 49774616437500*v^6 - 166241387812500*v^7 + 298935562500000*v^8 - 224201671875000*v^9)*x +
    (63657495 - 8522018505*v + 287950182525*v^2 - 3694649911875*v^3 + 13447182296250*v^4 + 145389176606250*v^5 - 2041557050531250*v^6 + 11832118676718750*v^7 - 39984499831640625*v^8 + 80516425412109375*v^9 - 81973736279296875*v^10 + 18917016064453125*v^11)*x^2 +
    (21613410225 - 595351208925*v + 3719908048725*v^2 + 42174774761625*v^3 - 714978856867500*v^4 + 2987403440456250*v^5 + 11083866971343750*v^6 - 177067034737031250*v^7 + 881522153708203125*v^8 - 2407935297673828125*v^9 + 4112839544501953125*v^10 - 5353515546240234375*v^11 + 5107594337402343750*v^12)*x^3

def nuB (x v : R) :=
    (-274791 - 42986834*v + 1001726550*v^2 + 1273893750*v^3 - 201405447000*v^4 + 2168305706250*v^5 - 10465410093750*v^6 + 25023859031250*v^7 - 24786740390625*v^8) +
    (-283291371 + 13238856378*v - 213436821960*v^2 + 578782129050*v^3 + 22861671214500*v^4 - 332096472146250*v^5 + 2281536779231250*v^6 - 9635243688281250*v^7 + 26370005542734375*v^8 - 43998332540625000*v^9 + 34807309558593750*v^10)*x +
    (22709201229 - 966125687868*v + 15856708639860*v^2 - 94007003425200*v^3 - 538610152212000*v^4 + 13168415984951250*v^5 - 105049389172668750*v^6 + 488321109292781250*v^7 - 1448369801390390625*v^8 + 2761225026419531250*v^9 - 3484075297464843750*v^10 + 3506794400214843750*v^11 - 2951054506054687500*v^12)*x^2 +
    (-315875987955 + 14782815760680*v - 270023900949990*v^2 + 2113399210477500*v^3 + 321733771227000*v^4 - 149262604977296250*v^5 + 1405485815928356250*v^6 - 6970452736447406250*v^7 + 20889186266620546875*v^8 - 37217907251121093750*v^9 + 35117716773304687500*v^10 - 11902586507753906250*v^11)*x^3

def nvB (x v : R) :=
    (-1099164 - 116164620*v - 438579900*v^2 + 43822984500*v^3 - 362526232500*v^4 + 550057837500*v^5 + 3337498687500*v^6 - 9244859062500*v^7) +
    (-1133165484 + 30813268860*v - 48135672900*v^2 - 4914829912500*v^3 + 55537233862500*v^4 - 256348357537500*v^5 + 489465772312500*v^6 + 678860519062500*v^7 - 6518456015625000*v^8 + 11807954718750000*v^9)*x +
    (90836804916 - 2266962479100*v + 13453621978500*v^2 + 111929964898500*v^3 - 1932972490507500*v^4 + 11062549749262500*v^5 - 31775675464687500*v^6 + 47455854471562500*v^7 - 101437140121875000*v^8 + 504677963390625000*v^9 - 747712575703125000*v^10 - 655789890234375000*v^11)*x^2 +
    (-1263503951820 + 30156136086780*v - 196298376822900*v^2 - 733088010748500*v^3 + 16299420571867500*v^4 - 94264851013762500*v^5 + 328771458631687500*v^6 - 1297742551506562500*v^7 + 6850898933175000000*v^8 - 27902421202078125000*v^9 + 74906899581796875000*v^10 - 149166977340234375000*v^11 + 177063270363281250000*v^12)*x^3


theorem crossB (D E : Euler R) (x v : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v) :
    (op x v (nuB x v) (D (nuB x v)) (nvB x v) (D (nvB x v)) (E (nvB x v))
      - 8*v*(35*A x-76*e x)*denB x v) * denB x v =
    A x * (2*(4-2700*v^2*x)*(nuB x v)*D (denB x v) +
      B v*nvB x v*(E (denB x v)-2*D (denB x v))) := by
  simp only [denB, nuB, nvB, Euler.mul, Euler.add, Euler.sub, Euler.pow, Euler.num,
    Euler.one, Euler.neg, dx, ex, dv, ev]
  norm_num
  unfold op cu cv A e B g
  grind -linarith


theorem invA (hu : IsUnit (-108:R)) : IsUnit (denA X (vp R)) := by
  apply inv_poly
  refine ⟨denA 0 X, ?_, ?_⟩
  · simp only [denA, vp, vX, map_add, map_mul, map_pow, map_sub, map_neg, map_zero,
      map_ofNat, constantCoeff_X, constantCoeff_C]
  · simpa [denA, map_ofNat] using hu

theorem viaA (w : P R) (hw : denA X (vp R)*w=1) (n : ℕ) :
    (denom n : R) * (4*diag n (F _ * gp R * (nuA X (vp R)*w))) = 8*(S (n+1):R) := by
  have dv : rd _ (vp R) = 0 := rd_C _
  have ev : liftEu (ld R) (vp R) = vp R := by unfold vp; rw [lift_C, vd_X]
  exact viaOp _ _ (combine (rd _) (liftEu (ld R)) X (vp R) _ _ _ w
    (crossA _ _ _ _ rd_X (lift_X _) dv ev) hw) n


theorem invB (hu : IsUnit (-2420:R)) : IsUnit (denB X (vp R)) := by
  apply inv_poly
  refine ⟨denB 0 X, ?_, ?_⟩
  · simp only [denB, vp, vX, map_add, map_mul, map_pow, map_sub, map_neg, map_zero,
      map_ofNat, constantCoeff_X, constantCoeff_C]
  · simpa [denB, map_ofNat] using hu

theorem viaB (w : P R) (hw : denB X (vp R)*w=1) (n : ℕ) :
    (denom n : R) * (4*diag n (F _ * gp R * (nuB X (vp R)*w))) = 8*(S (n+1):R) := by
  have dv : rd _ (vp R) = 0 := rd_C _
  have ev : liftEu (ld R) (vp R) = vp R := by unfold vp; rw [lift_C, vd_X]
  exact viaOp _ _ (combine (rd _) (liftEu (ld R)) X (vp R) _ _ _ w
    (crossB _ _ _ _ rd_X (lift_X _) dv ev) hw) n

end Eleven
open PowerSeries Trin Arxiv.«2603.29973»
namespace Eleven
noncomputable section
variable {R : Type*} [CommRing R]

                                                                                                                           
theorem modB {K : Type*} [CommRing K] [CharP K 3] (x v : K) :
    denB x v = 1 ∧ nuB x v = v := by
  unfold denB nuB
  constructor <;> grind -linarith

theorem mapped (f : R →+* Tri) (w : P R) (hw : denB X (vp R)*w=1)
    (n : ℕ) (hn : 0 < n) :
    f (4*diag n (F _ * gp R * (nuB X (vp R)*w))) = 0 := by
  letI := pChar Tri 3
  have h := congrArg (across f) hw
  have hd : across f (denB X (vp R)) = denB X (vp Tri) := by
    simp only [denB, map_pow, map_add, map_sub, map_mul, map_neg, map_ofNat, across_X, across_vp]
  have hu : across f (nuB X (vp R)) = nuB X (vp Tri) := by
    simp only [nuB, map_pow, map_add, map_sub, map_mul, map_neg, map_ofNat, across_X, across_vp]
  obtain ⟨hd',hu'⟩ := modB (X : P Tri) (vp Tri)
  rw [map_mul,hd,hd',one_mul,map_one] at h
  rw [map_mul,across_diag,map_mul (across f),map_mul (across f),across_F,across_gp,map_mul (across f),hu,hu',h,mul_one,
    mul_comm _ (vp Tri),diag_src,triZero n hn,mul_zero]

theorem away_unit (a : ℤ) : IsUnit (a : Localization.Away a) := by
  have h := IsLocalization.map_units (Localization.Away a)
    (⟨a, Submonoid.mem_powers _⟩ : Submonoid.powers a)
  have e : algebraMap ℤ (Localization.Away a) a = (a:Localization.Away a) := by
    simpa using map_intCast (algebraMap ℤ (Localization.Away a)) a
  exact e ▸ h

theorem divA (n : ℕ) : ∃ k : ℕ, denom n ∣ (-108:ℤ)^k * (8*S (n+1)) := by
  let R := Localization.Away (-108:ℤ)
  have hu : IsUnit (-108:R) := by simpa only [Int.cast_neg, Int.cast_ofNat] using away_unit (-108)
  obtain ⟨w,hw⟩ := (invA hu).exists_right_inv
  apply clear_away _ _ _ (by decide)
  refine ⟨4*diag n (F _ * gp R * (nuA X (vp R)*w)), ?_⟩
  rw [Int.cast_mul,Int.cast_ofNat]
  exact (viaA w hw n).symm

theorem divB (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, 3*denom n ∣ (-2420:ℤ)^k * (8*S (n+1)) := by
  let R := Localization.Away (-2420:ℤ)
  have hu : IsUnit (-2420:R) := by simpa only [Int.cast_neg, Int.cast_ofNat] using away_unit (-2420)
  obtain ⟨w,hw⟩ := (invB hu).exists_right_inv
  let f : R →+* Tri := IsLocalization.lift (M := Submonoid.powers (-2420:ℤ))
      (g := Int.castRingHom Tri) (by
        rintro ⟨m,⟨k,rfl⟩⟩
        change IsUnit ((Int.castRingHom Tri) ((-2420:ℤ)^k))
        rw [map_pow]
        exact (show IsUnit ((Int.castRingHom Tri) (-2420:ℤ)) by
          rw [show (Int.castRingHom Tri) (-2420:ℤ) = 1 by decide]
          exact isUnit_one).pow k)
  refine clear_three (-2420) (denom n) (8*S (n+1)) (by decide) f _ ?_ (mapped f w hw n hn)
  rw [Int.cast_mul,Int.cast_ofNat]
  exact (viaB w hw n).symm

theorem sun211_proved : ∀ (n : ℕ), 1 < n → ∃ z : ℤ,
    (∑ k ∈ Finset.range n, (76 * k + 35 : ℤ) * 2700 ^ (n - 1 - k) *
      ((Nat.centralBinom k : ℤ) * T k 31 (-32) * T (2 * k) 7 1)) =
    (3 * n * Nat.choose (2 * n - 1) (n - 1) : ℤ) * z ∧ Odd z := by
  apply reduction
  apply remove_pow
  exact fun n hn => merge _ _ (divA n) (divB n hn)
end
end Eleven

end SunTrinomialProofs.Conj2_11_i
