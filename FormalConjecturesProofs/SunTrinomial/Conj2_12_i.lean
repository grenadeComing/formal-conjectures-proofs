module

public import FormalConjecturesProofs.SunTrinomial.Defs

/-! Formal Lean 4 proof of Conjecture 2.12(i) from Zhi-Wei Sun, `arXiv:2603.29973v3`. -/

@[expose] public section

namespace SunTrinomialProofs.Conj2_12_i

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false



                                                                

section
open Polynomial Arxiv.«2603.29973»
namespace Sun212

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
end Sun212

namespace Sun212
@[simp] theorem tZero (b c : ℤ) : T 0 b c = 1 := by simp [T]
@[simp] theorem tOne (b c : ℤ) : T 1 b c = b := by
  simp only [T, pow_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
end Sun212
end
open Arxiv.«2603.29973» Finset
namespace Sun212

noncomputable def S (n : ℕ) : ℤ :=
  ∑ k ∈ range n, (96 * k + 25) * 22 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 37 36 * T (2 * k) 5 9)

theorem stepS (n : ℕ) :
    S (n+1) = 484 * S n +
      (96 * n + 25) * (((n.centralBinom:ℤ) * T n 37 36 * T (2*n) 5 9)) := by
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

end Sun212
namespace Sun212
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

end Sun212
open PowerSeries Arxiv.«2603.29973»
namespace Sun212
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

theorem rd_cf (n : ℕ) (f : R⟦X⟧) : coeff n (rd R f) = n * coeff n f := coeff_mk n (fun k => k * coeff k f)
theorem rd_X : rd R X = X := by ext n; simp [rd_cf, coeff_X]; split <;> simp_all
theorem rd_C (v : R) : rd R (C v) = 0 := by ext n; simp [rd_cf, coeff_C]; rintro rfl; simp
end
end Sun212
open PowerSeries Arxiv.«2603.29973»
namespace Sun212
noncomputable section
variable {R : Type*} [CommRing R]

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

end
end Sun212
namespace Sun212
noncomputable section
open PowerSeries Arxiv.«2603.29973»
variable {R : Type*} [CommRing R]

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
end Sun212
namespace Sun212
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

theorem integral_odd (hdiv : ∀ n : ℕ, denom n ∣ 4^(n+2)*(S (n+1))) (n : ℕ) :
    ∃ z : ℤ, S (n+1) = denom n*z ∧ Odd z := by
  induction n with
  | zero =>
    refine ⟨25, ?_, by decide⟩
    rw [stepS,show S 0=0 by simp [S]]
    norm_num [denom]
  | succ n ih =>
    obtain ⟨z,hz,_⟩ := ih
    let k := n+1
    let u : ℤ := 242*k*z + (96*k+25)*(T k 37 36*T (2*k) 5 9)
    have ht : ((k:ℤ))*k.centralBinom = 2*denom n := by
      unfold k denom
      rw [← mul_assoc]
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have he : S (k+1) = (k.centralBinom:ℤ)*u := by
      rw [stepS]
      unfold u
      change S k = denom n*z at hz
      linear_combination 484*hz - 242*z*ht
    have hd := hdiv k
    rw [he] at hd
    obtain ⟨w,hw⟩ := cancel_power k u hd
    refine ⟨w, ?_, ?_⟩
    · change S (k+1) = denom k*w
      rw [he,hw,denom]
      ring
    · have hb : (u:Bit) = 1 := by
        unfold u
        push_cast
        rw [T_bit 37 36 (by decide), T_bit 5 9 (by decide)]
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

end Sun212

                                                       

namespace Sun212
variable {R : Type*} [CommRing R]

def A (x : R) := 1-296*x+19600*x^2
def B (v : R) := 1-10*v-11*v^2
def e (x : R) := -(148*x)+19600*x^2
def g (v : R) := -(5*v)-11*v^2
def cu (x v : R) := (1-(22*v)^2*x)*(A x-2*e x)-(22*v)^2*x*A x
def cv (x v : R) := (g v-B v)*A x+2*e x*B v
def op (x v U Ux V Vx Vv : R) :=
  cu x v * U + 2*(1-(22*v)^2*x)*A x * Ux + cv x v * V + B v*A x*(Vv-2*Vx)
end Sun212
open PowerSeries Arxiv.«2603.29973»
namespace Sun212
noncomputable section
variable {R : Type*} [CommRing R]

def liftEu (D : Euler R) : Euler R⟦X⟧ where
  toFun f := mk fun n => D (coeff n f)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp
  prod f g := by
    ext n
    simp only [coeff_mk, coeff_mul, map_add, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => D.mul _ _

theorem lift_cf (D : Euler R) (n : ℕ) (f : R⟦X⟧) :
    coeff n (liftEu D f) = D (coeff n f) := coeff_mk n (fun k => D (coeff k f))
theorem lift_X (D : Euler R) : liftEu D X = 0 := by
  ext n
  rw [lift_cf, coeff_X]
  split <;> simp [D.one]
theorem lift_C (D : Euler R) (v : R) : liftEu D (C v) = C (D v) := by
  ext n
  rw [lift_cf, coeff_C, coeff_C]
  split <;> simp
end
end Sun212
open PowerSeries Arxiv.«2603.29973»
namespace Sun212
noncomputable section
variable {R : Type*} [CommRing R]

def F (R : Type*) [CommRing R] : R⟦X⟧ := mk fun n => (4:R)^n * (T n 37 36 : R)
def G (R : Type*) [CommRing R] : R⟦X⟧ := mk fun n => (T n 5 9 : R)

theorem cf_F (n : ℕ) : coeff n (F R) = (4:R)^n*(T n 37 36:R) := coeff_mk _ _
theorem cf_G (n : ℕ) : coeff n (G R) = (T n 5 9:R) := coeff_mk _ _

theorem rd_F : A X * rd R (F R) = -e X * F R := by
  have t := solveTR (F R) 148 19600 (by norm_num [cf_F]) (by
    intro n
    have h := recCast (R:=R) n 37 36
    norm_num at h
    simp only [cf_F, pow_succ]
    linear_combination 16*(4:R)^n*h)
  simp only [map_mul, map_neg, map_ofNat] at t
  unfold A e
  linear_combination t

theorem rd_G : rd R (B X * G R) = g X * G R := by
  have t := solveTR (G R) 5 (-11) (by simp [cf_G]) (by
    intro n
    have h := recCast (R:=R) n 5 9
    norm_num at h
    simp only [cf_G]
    linear_combination h)
  simp only [map_mul, map_neg, map_ofNat] at t
  simp only [B, g, Euler.mul, Euler.add, Euler.sub, Euler.pow, Euler.num, Euler.one, Euler.neg, rd_X]
  norm_num
  linear_combination t
end
end Sun212
namespace Sun212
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
end Sun212
namespace Sun212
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
    (4:R)^n*(T n 37 36:R)*(T (2*n) 5 9:R) := by
  rw [vp, gp, diag_val, coeff_C_mul, coeff_mul_C, cf_F, vx_single,
      HahnSeries.coeff_single_mul, add_sub_cancel_right, one_mul,
      show 2*(n:ℤ) = ↑(2*n:ℕ) by push_cast; rfl]
  rw [show (4:LaurentSeries R)^n * (T n 37 36:LaurentSeries R) =
      ↑((4:ℤ)^n * T n 37 36) by push_cast; rfl, hi_mul, hp_cf, cf_G]
  push_cast
  rfl

theorem diag_src_full (n : ℕ) :
    diag n (vp R * ((25*F (LaurentSeries R)+96*rd _ (F _))*gp R)) =
    (96*n+25)*((4:R)^n*(T n 37 36:R)*(T (2*n) 5 9:R)) := by
  let Y := F (LaurentSeries R)
  have hd : rd _ (vp R * (Y*gp R)) = vp R*(rd _ Y * gp R) := by
    simp only [Euler.mul, vp, gp, rd_C, zero_mul, mul_zero, zero_add, add_zero]
  change diag n (vp R * ((25*Y+96*rd _ Y)*gp R)) = _
  rw [show vp R * ((25*Y+96*rd _ Y)*gp R) =
      25*(vp R * (Y*gp R)) + 96*rd _ (vp R*(Y*gp R)) by rw [hd]; ring,
      map_add, diag_num, diag_num, diag_D]
  unfold Y
  rw [diag_src]
  ring
end
end Sun212
namespace Sun212
noncomputable section
open PowerSeries Arxiv.«2603.29973»
variable {R : Type*} [CommRing R]

def equation (Y Z : P R) : Prop :=
    (1-(22*vp R)^2*X)*(Y+2*rd _ Y) - (22*vp R)^2*X*Y +
      (liftEu (ld R) Z-2*rd _ Z-Z) =
      3*vp R*((25*F _+96*rd _ (F _))*gp R)

theorem diag_rec (Y Z : P R) (h : equation Y Z) (n : ℕ) :
    (2*n+1)*diag n Y -
      484*diag n (vp R*(vp R*(X*(2*Y+2*rd _ Y)))) =
      3*((96*n+25)*((4:R)^n*(T n 37 36:R)*(T (2*n) 5 9:R))) := by
  have e1 : (Y+2*rd _ Y)-484*(vp R*(vp R*(X*(2*Y+2*rd _ Y))))+
      (liftEu (ld R) Z-2*rd _ Z-Z) =
      3*(vp R*((25*F _+96*rd _ (F _))*gp R)) := by
    unfold equation at h
    linear_combination h
  have e2 := congrArg (diag n) e1
  rw [map_add, map_sub, map_add, diag_num, diag_D, diag_num, map_sub, map_sub,
      diag_E, diag_num, diag_D, diag_num, diag_src_full] at e2
  linear_combination e2

theorem transfer (Y Z : P R) (h : equation Y Z) (n : ℕ) :
    ((2*(n:R)+1)*(n.centralBinom:R))*diag n Y = 3*4^n*(S (n+1):R) := by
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
    simp only [pow_succ] at q ⊢
    linear_combination ((n+1).centralBinom:R)*q + 1936*ih +
      968*diag n Y*t n
end
end Sun212

                                                                   

namespace Sun212
variable {R : Type*} [CommRing R]

                                                                 
                                                                 
                                                              
theorem pole (D E : Euler R) (x v p l m z f : R)
    (dx : D x = x) (ex : E x = 0) (dp : D p = 0)
    (dm : D m = 0) (dl : D l = 0)
    (hz : (1+p*x)*z = 1)
    (h1 : -2*(22*v)^2*l - B v*m*E p = (2*l-2*B v*m)*p)
    (h2 : x*(cu x v * l + cv x v*m + A x*(B v*E m+2*l-2*B v*m)) = f*(1+p*x)) :
    op x v (l*(x*z)) (D (l*(x*z))) (m*(x*z)) (D (m*(x*z))) (E (m*(x*z))) = f := by
  have t1 : D (x*z) = x*z^2 := by
    rw [D.mul, D.inv hz, D.add, D.one, D.mul, dp, dx]
    linear_combination -x*z*hz
  have t2 : E (x*z) = -E p*x^2*z^2 := by
    rw [E.mul, E.inv hz, E.add, E.one, E.mul, ex]
    ring
  unfold op
  rw [D.mul, dl, D.mul m, dm, E.mul m, t1, t2]
  linear_combination z*h2 + f*hz + A x*x^2*z^2*h1 + A x*x*z*(2*l-2*B v*m)*hz
def flux (D E : Euler R) (x v U V : R) := op x v U (D U) V (D V) (E V)
theorem flux_add (D E : Euler R) (x v u₁ u₂ v₁ v₂ : R) :
    flux D E x v (u₁+u₂) (v₁+v₂) = flux D E x v u₁ v₁ + flux D E x v u₂ v₂ := by
  simp only [flux, op, Euler.add]
  ring


def p1 (v : R) := - 154 - 396*v - 726*v^2
def l1 (v : R) := 105 - 635*v - 5225*v^2 - 5445*v^3
def m1 (v : R) := 105 + 550*v + 605*v^2
def f1 (x v : R) := x*((- 380*v - 5720*v^2 - 7260*v^3) + x*(14000*v + 804320*v^2 + 1074480*v^3))

theorem fluxStep1 (D E : Euler R) (x v a : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v)
    (ha : (1+p1 v*x)*a = 1) :
    flux D E x v (l1 v*(x*a)) (m1 v*(x*a)) = f1 x v := by
  apply pole D E x v (p1 v) _ _ _ _ dx ex _ _ _ ha
  all_goals
    simp only [p1, m1, l1, B, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
      Euler.pow, Euler.neg, dv, ev, f1, cu, cv, A, e, g]
    <;> norm_num <;> ring

def p2 (v : R) := - 220 + 264*v
def l2 (v : R) := - 3020 + 35032*v - 19932*v^2
def m2 (v : R) := - 3020 + 6644*v
def f2 (x v : R) := x*((16308*v - 26576*v^2 + 73084*v^3) + x*(- 1775760*v + 4571072*v^2 - 10816432*v^3))

theorem fluxStep2 (D E : Euler R) (x v a : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v)
    (ha : (1+p2 v*x)*a = 1) :
    flux D E x v (l2 v*(x*a)) (m2 v*(x*a)) = f2 x v := by
  apply pole D E x v (p2 v) _ _ _ _ dx ex _ _ _ ha
  all_goals
    simp only [p2, m2, l2, B, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
      Euler.pow, Euler.neg, dv, ev, f2, cu, cv, A, e, g]
    <;> norm_num <;> ring

def p3 (v : R) := - 210 + 132*v + 242*v^2
def l3 (v : R) := 1260 - 12996*v - 9900*v^2 + 4356*v^3
def m3 (v : R) := 1260 - 792*v - 4356*v^2
def f3 (x v : R) := x*((- 5904*v - 9504*v^2 - 17424*v^3) + x*(624960*v + 494208*v^2 + 2578752*v^3))

theorem fluxStep3 (D E : Euler R) (x v a : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v)
    (ha : (1+p3 v*x)*a = 1) :
    flux D E x v (l3 v*(x*a)) (m3 v*(x*a)) = f3 x v := by
  apply pole D E x v (p3 v) _ _ _ _ dx ex _ _ _ ha
  all_goals
    simp only [p3, m3, l3, B, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
      Euler.pow, Euler.neg, dv, ev, f3, cu, cv, A, e, g]
    <;> norm_num <;> ring

def p4 (v : R) := - 20 + 176*v
def l4 (v : R) := 1000 - 3400*v - 4400*v^2
def m4 (v : R) := 1000 + 2200*v
def f4 (x v : R) := x*((10400*v + 41800*v^2 + 24200*v^3) + x*(- 1568000*v - 5869600*v^2 - 3581600*v^3))

theorem fluxStep4 (D E : Euler R) (x v a : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v)
    (ha : (1+p4 v*x)*a = 1) :
    flux D E x v (l4 v*(x*a)) (m4 v*(x*a)) = f4 x v := by
  apply pole D E x v (p4 v) _ _ _ _ dx ex _ _ _ ha
  all_goals
    simp only [p4, m4, l4, B, Euler.mul, Euler.add, Euler.sub, Euler.num, Euler.one,
      Euler.pow, Euler.neg, dv, ev, f4, cu, cv, A, e, g]
    <;> norm_num <;> ring

def U (x v a b c d : R) :=
  75*v + l1 v*(x*a) + l2 v*(x*b) + l3 v*(x*c) + l4 v*(x*d)
def V (x v a b c d : R) :=
  0 + m1 v*(x*a) + m2 v*(x*b) + m3 v*(x*c) + m4 v*(x*d)

theorem certificate (D E : Euler R) (x v a b c d : R)
    (dx : D x = x) (ex : E x = 0) (dv : D v = 0) (ev : E v = v)
    (ha : (1+p1 v*x)*a = 1) (hb : (1+p2 v*x)*b = 1)
    (hc : (1+p3 v*x)*c = 1) (hd : (1+p4 v*x)*d = 1) :
    flux D E x v (U x v a b c d) (V x v a b c d) = 3*v*(25*A x-96*e x) := by
  unfold U V
  rw [flux_add, flux_add, flux_add, flux_add,
      fluxStep1 D E x v a dx ex dv ev ha, fluxStep2 D E x v b dx ex dv ev hb,
      fluxStep3 D E x v c dx ex dv ev hc, fluxStep4 D E x v d dx ex dv ev hd]
  simp only [flux, op, map_zero, Euler.mul, Euler.num, dv]
  unfold cu A e f1 f2 f3 f4
  ring

theorem differential (D E : Euler R) (x v F G U V : R)
    (df : A x * D F = -e x * F) (ef : E F = 0) (dg : D G = 0)
    (eg : E (B v*G) = g v * G) (db : D (B v) = 0) (unit : IsUnit (A x))
    (h : op x v U (D U) V (D V) (E V) = 3*v*(25*A x-96*e x)) :
    (1-(22*v)^2*x)*(F*G*U+2*D (F*G*U)) - (22*v)^2*x*(F*G*U) +
      (E (F*(B v*G)*V)-2*D (F*(B v*G)*V)-F*(B v*G)*V) =
      3*v*((25*F+96*D F)*G) := by
  apply unit.mul_right_cancel
  rw [D.mul, D.mul F, dg, E.mul, E.mul F, ef, eg, D.mul _ V, D.mul F, D.mul (B v), db, dg]
  unfold op cu cv at h
  linear_combination F*G*h + (2*(1-(22*v)^2*x)*G*U-2*B v*G*V-3*v*96*G)*df

end Sun212
namespace Sun212
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

def ans (a b c d : P R) : P R := F _ * gp R * U X (vp R) a b c d

theorem deriv_gp : liftEu (ld R) (B (vp R)*gp R) = g (vp R)*gp R := by
  have h := congrArg (fun z => (C (hp R z) : P R)) (rd_G (R:=R))
  rw [← vd, ← lift_C] at h
  simp only [B, g, map_mul, map_sub, map_add, map_ofNat, map_pow, map_neg, map_one] at h
  exact h

theorem fixed_F : liftEu (ld R) (F (LaurentSeries R)) = 0 := by
  ext n
  rw [lift_cf, cf_F, Euler.mul, Euler.pow, Euler.num,
    show (ld R).toAddMonoidHom (Arxiv.«2603.29973».T n 37 36 : LaurentSeries R) = 0 by
      rw [← zsmul_one, map_zsmul, show (ld R).toAddMonoidHom 1 = 0 from (ld R).one, smul_zero]]
  simp

theorem build (a b c d : P R)
    (ha : (1+p1 (vp R)*X)*a = 1) (hb : (1+p2 (vp R)*X)*b = 1)
    (hc : (1+p3 (vp R)*X)*c = 1) (hd : (1+p4 (vp R)*X)*d = 1) (n : ℕ) :
    ((2*(n:R)+1)*(n.centralBinom:R))*diag n (ans a b c d) = 3*4^n*(S (n+1):R) := by
  refine transfer (ans a b c d) (F _ * (B (vp R)*gp R)*V X (vp R) a b c d) ?_ n
  have dv : rd _ (vp R) = 0 := rd_C _
  have ev : liftEu (ld R) (vp R) = vp R := by unfold vp; rw [lift_C, vd_X]
  have he := certificate (rd _) (liftEu (ld R)) X (vp R) a b c d rd_X (lift_X _) dv ev ha hb hc hd
  apply differential (rd _) (liftEu (ld R)) X (vp R) _ _ _ _ rd_F fixed_F (rd_C _) deriv_gp _ _ he
  · simp only [B, Euler.add, Euler.sub, Euler.mul, Euler.num, Euler.one, Euler.pow, dv]
    ring
  · exact isUnit_iff_constantCoeff.mpr (by simp [A])

end
end Sun212

                                                

namespace Sun212
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R]

abbrev M := ZMod 3
theorem mapG {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f (G R) = G S := by
  ext n
  rw [coeff_map, cf_G, cf_G, map_intCast]

theorem sqG_int : B X * G ℤ * G ℤ = 1 := by
  have hb : rd ℤ (B X) = 2*g X := by
    simp only [B, g, Euler.add, Euler.sub, Euler.mul, Euler.one, Euler.neg, Euler.num, Euler.pow, rd_X]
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
  rw [coeff_map, cf_F, cf_F, map_mul, map_pow, map_ofNat, map_intCast]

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


theorem rationalG : (1+X)*G M = 1 := by
  letI := psChar M 3
  have h : B (X:M⟦X⟧) = (1+X)^2 := by unfold B; grind
  have he : ((1+X)*G M)^2 = 1^2 := by
    rw [mul_pow, ← h, sq (G M), ← mul_assoc, sqG, one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with t|t
  · exact t
  · have hh := congrArg constantCoeff t
    have hz : constantCoeff (G M) = 1 := by rw [← coeff_zero_eq_constantCoeff,cf_G]; simp
    simp only [map_add, map_mul, map_one, map_neg, constantCoeff_X, hz, add_zero, mul_one] at hh
    exact absurd hh (by decide)

theorem rationalGp : (1+vp M)*gp M=1 := by
  have h := congrArg (fun z => (C (hp M z) : P M)) rationalG
  simp only [map_mul, map_add, map_one] at h
  exact h
end
end Sun212
namespace Sun212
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
end Sun212
namespace Sun212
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


theorem small_F : F (LaurentSeries R) ∈ small R := by
  intro n i hi
  rw [cf_F, show (4:LaurentSeries R)^n * (Arxiv.«2603.29973».T n 37 36:LaurentSeries R) =
      ↑((4:ℤ)^n * Arxiv.«2603.29973».T n 37 36) * 1 by push_cast; ring,
      hi_mul, HahnSeries.coeff_one, if_neg (by omega), mul_zero]

theorem small_inv (T Y : P R) (ht : T ∈ small R) (h0 : constantCoeff T = 0)
    (h : (1-T)*Y=1) : Y ∈ small R := by
  apply small_div ht
  · rw [coeff_zero_eq_constantCoeff, h0]
  · rw [h]
    exact (small R).one_mem

theorem reduced [CharP R 3] (x v a b c d : R) :
    U x v a b c d = (1+v)*(v*x*a + x*b + (x+v*x)*d) := by
  unfold U l1 l2 l3 l4
  grind

theorem den_reduced [CharP R 3] (x v : R) :
    1+p1 v*x = 1-x ∧ 1+p2 v*x = 1-x ∧ 1+p4 v*x = 1-(v*x-x) := by
  unfold p1 p2 p4
  grind

theorem vanishing (a b c d : P M)
    (ha : (1+p1 (vp M)*X)*a = 1) (hb : (1+p2 (vp M)*X)*b = 1)
    (hd : (1+p4 (vp M)*X)*d = 1) (n : ℕ) : diag n (ans a b c d) = 0 := by
  letI := pChar M 3
  obtain ⟨ra,rb,rd'⟩ := den_reduced X (vp M)
  rw [ra] at ha
  rw [rb] at hb
  rw [rd'] at hd
  have sa := small_inv X a small_X (by simp) ha
  have sb := small_inv X b small_X (by simp) hb
  have sd := small_inv _ d ((small M).sub_mem small_vX small_X) (by simp) hd
  unfold ans
  rw [reduced, ← mul_assoc, mul_assoc (F _), mul_comm (gp M), rationalGp, mul_one]
  apply small_diag _ n
  exact (small M).mul_mem small_F ((small M).add_mem
    ((small M).add_mem ((small M).mul_mem small_vX sa) ((small M).mul_mem small_X sb))
    ((small M).mul_mem ((small M).add_mem small_X small_vX) sd))

theorem mod_zero (f : R →+* M) (a b c d : P R)
    (ha : (1+p1 (vp R)*X)*a = 1) (hb : (1+p2 (vp R)*X)*b = 1)
    (hd : (1+p4 (vp R)*X)*d = 1) (n : ℕ) : f (diag n (ans a b c d)) = 0 := by
  have ta := congrArg (across f) ha
  have tb := congrArg (across f) hb
  have td := congrArg (across f) hd
  rw [across_diag]
  simp only [ans, U, p1, p2, p4, l1, l2, l3, l4, map_one, map_ofNat, map_add, map_mul, map_pow,
    map_sub, map_neg, across_X, across_vp, across_gp, across_F] at ta tb td ⊢
  exact vanishing (across f a) (across f b) (across f c) (across f d) ta tb td n
end
end Sun212

                                                   

namespace Sun212
open PowerSeries

theorem multiplied (n : ℕ) : denom n ∣ 4^(n+2)*S (n+1) := by
  have hu (p : P ℤ) : IsUnit (1+p*X) := isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨a,ha⟩ := (hu (p1 (vp ℤ))).exists_right_inv
  obtain ⟨b,hb⟩ := (hu (p2 (vp ℤ))).exists_right_inv
  obtain ⟨c,hc⟩ := (hu (p3 (vp ℤ))).exists_right_inv
  obtain ⟨d,hd⟩ := (hu (p4 (vp ℤ))).exists_right_inv
  have hz : ((diag n (ans a b c d) : ℤ) : ZMod 3) = 0 :=
    mod_zero (Int.castRingHom M) a b c d ha hb hd n
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz
  have h := build a b c d ha hb hc hd n
  rw [hw] at h
  push_cast at h
  refine ⟨16*w, ?_⟩
  unfold denom
  rw [pow_add]
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  linear_combination -16*h
end Sun212

theorem sun212_proved : ∀ (n : ℕ), 0 < n → ∃ z : ℤ,
    (∑ k ∈ Finset.range n, (96 * k + 25 : ℤ) * 22 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * Arxiv.«2603.29973».T k 37 36 * Arxiv.«2603.29973».T (2 * k) 5 9)) =
    (n * Nat.choose (2 * n - 1) (n - 1) : ℤ) * z ∧
    Odd z := by
  intro n hn
  obtain _|n := n
  · omega
  rw [Sun212.denom_eq]
  exact Sun212.integral_odd Sun212.multiplied n

end SunTrinomialProofs.Conj2_12_i
