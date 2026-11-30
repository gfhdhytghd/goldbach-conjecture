import Std
import Init.Grind.Ordered.Field

namespace Sub55CenteredGoldbach1Plus1.Buchstab
set_option maxHeartbeats 2000000

/-- A predicate on rational strict lower tests for a real value. -/
abbrev Cut := Rat → Prop
def Within (f : Cut) (l h : Rat) := (∀ x, x<l → f x) ∧ (∀ x, f x → x≤h)
def point (a : Rat) : Cut := (· < a)
def plus (f g : Cut) : Cut := fun q => ∃ v, f v ∧ g (q-v)
def over (f : Cut) (m : Rat) : Cut := fun q => f (m*q)
def times (m : Rat) (f : Cut) : Cut := fun q => f (q/m)

theorem weaken {f : Cut} {a b c d : Rat} (h : Within f b c) (l : a≤b) (u : c≤d) :
    Within f a d := ⟨fun x hx => h.1 x (by grind),fun x hx => Rat.le_trans (h.2 x hx) u⟩
theorem known (v : Rat) : Within (point v) v v := ⟨fun _ h => h,fun _ h => Rat.le_of_lt h⟩
theorem added {f g : Cut} {a b c d : Rat} (hf : Within f a b) (hg : Within g c d) :
    Within (plus f g) (a+c) (b+d) := by
  constructor
  · intro q h
    exact ⟨(a+q-c)/2,hf.1 _ (by grind),hg.1 _ (by grind)⟩
  · rintro q ⟨v,h,k⟩
    have := hf.2 v h
    have := hg.2 (q-v) k
    grind

theorem divide_bounds {f : Cut} {a b l h m : Rat} (H : Within f a b) (p : 0<m)
    (lo : m*l≤a) (hi : b≤m*h) : Within (over f m) l h := by
  constructor
  · intro x hx
    exact H.1 _ (Std.lt_of_lt_of_le (Rat.mul_lt_mul_of_pos_left hx p) lo)
  · intro x hx
    exact Rat.le_of_mul_le_mul_left (Rat.le_trans (H.2 _ hx) hi) p

theorem multiply_bounds {f : Cut} {a b m : Rat} (H : Within f a b) (p : 0<m) :
    Within (times m f) (m*a) (m*b) := by
  have hm := Rat.mul_inv_cancel m (Rat.ne_of_gt p)
  have hp := Rat.inv_pos.mpr p
  constructor
  · intro q h
    have := Rat.mul_lt_mul_of_pos_right h hp
    apply H.1
    rw [Rat.div_def]
    grind
  · intro q h
    have h' := H.2 (q/m) h
    have h'' := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt p)
    rw [Rat.div_def] at h''
    grind

/-- Lower step integrals. The partition can have arbitrary rational breakpoints. -/
inductive LowerSum (f : Rat → Cut) : Rat → Rat → Rat → Prop where
  | nil (a : Rat) : LowerSum f a a 0
  | cons {a b c v w : Rat} (ab : a<b) (below : ∀ t, a≤t → t≤b → f t v)
    (rest : LowerSum f b c w) : LowerSum f a c ((b-a)*v+w)

def integral (f : Rat → Cut) (t : Rat) : Cut := fun q => ∃ v, LowerSum f 0 t v ∧ q<v

private theorem ordered {f : Rat → Cut} {a b v : Rat} (h : LowerSum f a b v) : a≤b := by
  induction h with
  | nil => exact Rat.le_refl
  | cons ab _ _ ih => exact Rat.le_trans (Rat.le_of_lt ab) ih

private theorem upper_sum {f : Rat → Cut} {a b v u : Rat} (h : LowerSum f a b v)
    (bound : ∀ t, a≤t → t≤b → ∀ q, f t q → q≤u) : v≤(b-a)*u := by
  induction h with
  | nil => grind
  | @cons a x b v w ax below rest ih =>
    have xb := ordered rest
    have hv := bound a (Rat.le_refl) (by grind) v (below a (Rat.le_refl) (by grind))
    have hw := ih (fun t l r => bound t (by grind) r)
    have := Rat.mul_le_mul_of_nonneg_left hv (show 0≤x-a by grind)
    grind

theorem integral_bounds {f : Rat → Cut} {t l u : Rat} (nn : 0≤t)
    (H : ∀ x, 0≤x → x≤t → Within (f x) l u) : Within (integral f t) (t*l) (t*u) := by
  constructor
  · intro q hq
    by_cases ht : t=0
    · subst t; exact ⟨0,.nil _,by grind⟩
    have tp : 0<t := by grind
    have ip := Rat.inv_pos.mpr tp
    have inv := Rat.mul_inv_cancel t ht
    let v := (q*t⁻¹+l)/2
    have less := Rat.mul_lt_mul_of_pos_right hq ip
    have vl : v<l := by dsimp [v]; grind
    have hv := Rat.mul_lt_mul_of_pos_left (show q*t⁻¹<v by dsimp [v]; grind) tp
    exact ⟨(t-0)*v+0,.cons tp (fun x a b => (H x a b).1 v vl) (.nil _),by grind⟩
  · rintro q ⟨w,ws,hw⟩
    have := upper_sum ws (fun x a b => (H x a b).2)
    grind

def part (t : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => part t n + 2*t^(2*n+1)/((2*n+1:Nat):Rat)
def rem10 (t : Rat) (n : Nat) := 2*t^(2*n+1)/(21*(1-t*t))
def logCut (t : Rat) : Cut := fun q => ∃ n, q<part t n

private theorem tail_algebra (A p t k : Rat) (pn : 0≤p) (kl : 21≤k)
    (dp : 0<21*(1-t*t)) :
    A+2*p/k+2*(p*t*t)/(21*(1-t*t)) ≤ A+2*p/(21*(1-t*t)) := by
  have kp : 0<k := by grind
  have inv := Rat.mul_inv_cancel k (Rat.ne_of_gt kp)
  have kd := Rat.mul_le_mul_of_nonneg_right kl (Rat.le_of_lt (Rat.inv_pos.mpr kp))
  have bound := Rat.mul_le_mul_of_nonneg_left kd pn
  have dk := Rat.mul_inv_cancel _ (Rat.ne_of_gt dp)
  have eq : 2*p/(21*(1-t*t)) = 2*p/21 + 2*(p*t*t)/(21*(1-t*t)) := by
    rw [Rat.div_def,Rat.div_def,Rat.div_def]
    calc
      _ = (2*p/21)*(21*t*t*(21*(1-t*t))⁻¹+1) := by grind
      _ = _ := by grind
  rw [eq]
  have main : 2*p/k≤2*p/21 := by
    apply Rat.le_of_mul_le_mul_right (c:=21) _ (by decide)
    rw [Rat.div_mul_cancel (by decide : (21:Rat)≠0), Rat.div_def]
    rw [inv] at bound
    grind
  grind

private theorem tail_step {t : Rat} (ht : 0≤t) (cap : t≤1/3) (n : Nat) (hn : 10≤n) :
    part t (n+1)+rem10 t (n+1) ≤ part t n+rem10 t n := by
  have pn : 0≤t^(2*n+1) := Rat.pow_nonneg ht
  have tt := Rat.mul_le_mul_of_nonneg_right cap ht
  have d : 0<21*(1-t*t) := by grind
  have k := Rat.natCast_le_natCast.mpr (show (21:Nat)≤2*n+1 by omega)
  have pow : t^(2*(n+1)+1)=t^(2*n+1)*t*t := by
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega]
    simp only [Rat.pow_succ]
  simpa only [part,rem10,pow] using tail_algebra (part t n) (t^(2*n+1)) t ((2*n+1:Nat):Rat) pn k d

theorem log_enclosure {t : Rat} (ht : 0≤t) (cap : t≤1/3) :
    Within (logCut t) (part t 10) (part t 10+rem10 t 10) := by
  have mono (j : Nat) : part t j ≤ part t (j+1) := by
    have hv := (show 0≤t^(2*j+1) from Rat.pow_nonneg ht)
    have kp := Rat.natCast_pos.mpr (show 0<2*j+1 by omega)
    have nn := Rat.mul_nonneg (show 0 ≤ 2*t^(2*j+1) by grind) (Rat.le_of_lt (Rat.inv_pos.mpr kp))
    simp only [part,Rat.div_def]; grind
  have pos : 0<21*(1-t*t) := by have := Rat.mul_le_mul_of_nonneg_right cap ht; grind
  have tail (n : Nat) : 0≤rem10 t n := by
    apply Rat.mul_nonneg _ (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    have := (show 0≤t^(2*n+1) from Rat.pow_nonneg ht)
    grind
  constructor
  · exact fun q h => ⟨10,h⟩
  · rintro q ⟨n,h⟩
    by_cases big : 10≤n
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le big
      have bound (i : Nat) : part t (10+i)+rem10 t (10+i) ≤ part t 10+rem10 t 10 := by
        induction i with
        | zero => exact Rat.le_refl
        | succ i ih => exact Rat.le_trans (tail_step ht cap (10+i) (by omega)) ih
      have := bound k
      have := tail (10+k)
      grind
    · have reach (j k : Nat) : part t j ≤ part t (j+k) := by
        induction k with
        | zero => exact Rat.le_refl
        | succ k ih => exact Rat.le_trans ih (mono _)
      have h' := reach n (10-n)
      rw [show n+(10-n)=10 by omega] at h'
      have := tail 10
      grind

def N : Nat := 64
def Q : Nat := 1000000
def shift (j : Nat) : Rat := ((j:Rat)-2*N)/(j:Rat)
def anchor (j : Nat) := times ((N*Q:Nat):Rat) (plus (point 1) (logCut (shift j)))

/-- NQ times u omega(u) at u=(j+t)/N. The integrals are actual suprema
of rational lower sums. No analytic estimate is a field of this definition. -/
def mass (j : Nat) (t : Rat) : Cut :=
  if j<2*N then point ((N*Q:Nat):Rat)
  else
    let a := if j≤3*N then anchor j else mass (j-1) 1
    plus a (integral (fun v => over (mass (j-N) v) (((j-N:Nat):Rat)+v)) t)
termination_by j
decreasing_by all_goals unfold N at *; omega

def value (j : Nat) (t : Rat) := over (mass j t) ((j:Rat)+t)

end Sub55CenteredGoldbach1Plus1.Buchstab
