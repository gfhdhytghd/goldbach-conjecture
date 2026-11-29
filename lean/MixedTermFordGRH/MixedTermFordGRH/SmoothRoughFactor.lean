import MixedTermFordGRH.Hyperbola

namespace MixedTermFordGRH

def Smooth (z n : Nat) : Prop := ∀ p, Prime p → p ∣ n → p ≤ z
def Rough (z n : Nat) : Prop := ∀ p, Prime p → p ∣ n → z < p

theorem smooth_rough_coprime (hs : Smooth z s) (hr : Rough z b) : Nat.gcd s b = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hds hdb
  by_cases hd : 0 < d
  · apply Classical.byContradiction
    intro h
    obtain ⟨ps,he,hh⟩ := exists_prime_factor_list d hd
    cases ps with
    | nil => simp_all
    | cons p ps =>
      have hp := hh p (by simp)
      have hpd : p ∣ d := he ▸ Nat.dvd_mul_right p ps.prod
      exact (Nat.not_lt_of_ge (hs p hp (Nat.dvd_trans hpd hds))) (hr p hp (Nat.dvd_trans hpd hdb))
  · have ez : d = 0 := by omega
    subst d
    have hs₀ := Nat.eq_zero_of_zero_dvd hds
    have hb₀ := Nat.eq_zero_of_zero_dvd hdb
    have p₂ : Prime 2 := ⟨by decide, fun v hv => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hv
      have hn : v ≠ 0 := by rintro rfl; simp at hv
      omega⟩
    have := hs 2 p₂ (hs₀ ▸ Nat.dvd_zero _)
    have := hr 2 p₂ (hb₀ ▸ Nat.dvd_zero _)
    omega

theorem factor_unique (hx : Smooth z s) (hy : Rough z b)
    (hx' : Smooth z t) (hy' : Rough z c) (e : s*b = t*c) : s = t ∧ b = c := by
  have hs : s ∣ t := (show Nat.Coprime s c from smooth_rough_coprime hx hy').dvd_of_dvd_mul_right
    (e ▸ Nat.dvd_mul_right s b)
  have ht : t ∣ s := (show Nat.Coprime t b from smooth_rough_coprime hx' hy).dvd_of_dvd_mul_right
    (e.symm ▸ Nat.dvd_mul_right t c)
  have hb : b ∣ c := (show Nat.Coprime b t from (Nat.coprime_comm.mp (smooth_rough_coprime hx' hy))).dvd_of_dvd_mul_left
    (e ▸ Nat.dvd_mul_left b s)
  have hc : c ∣ b := (show Nat.Coprime c s from (Nat.coprime_comm.mp (smooth_rough_coprime hx hy'))).dvd_of_dvd_mul_left
    (e.symm ▸ Nat.dvd_mul_left c t)
  exact ⟨Nat.dvd_antisymm hs ht,Nat.dvd_antisymm hb hc⟩

theorem unique_smooth_rough_factorization (z n : Nat) (hn : 0 < n) :
    ∃ s b, n = s*b ∧ Smooth z s ∧ Rough z b ∧ Nat.gcd s b = 1 ∧
      ∀ t c, n = t*c → Smooth z t → Rough z c → s = t ∧ b = c := by
  obtain ⟨ps,he,hh⟩ := exists_prime_factor_list n hn
  let xs := ps.filter (· ≤ z)
  let ys := ps.filter (fun p => !decide (p ≤ z))
  have hp : (xs++ys).Perm ps := List.filter_append_perm ..
  have e : n = xs.prod * ys.prod := by simpa [he] using hp.prod_nat.symm
  have sm : Smooth z xs.prod := by
    intro p h hd
    have mem := (prime_dvd_prod_iff h (fun q hq => hh q (List.mem_filter.mp hq).1)).mp
      (show p ∣ (ps.filter (· ≤ z)).prod from hd)
    simpa using (List.mem_filter.mp mem).2
  have ro : Rough z ys.prod := by
    intro p h hd
    have mem := (prime_dvd_prod_iff h (fun q hq => hh q (List.mem_filter.mp hq).1)).mp
      (show p ∣ (ps.filter (fun q => !decide (q ≤ z))).prod from hd)
    simpa using (List.mem_filter.mp mem).2
  exact ⟨_,_,e,sm,ro,smooth_rough_coprime sm ro,
    fun _ _ e' sm' ro' => factor_unique sm ro sm' ro' (e.symm.trans e')⟩

def pairs (xs : List α) (ys : List β) := xs.flatMap (fun a => ys.map (Prod.mk a))

@[simp] theorem mem_pairs {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by simp [pairs]

theorem pairs_nodup (hx : xs.Nodup) (hy : ys.Nodup) : (pairs xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact hy.map _ (fun p q h e => h (congrArg Prod.snd e))
  · apply hx.imp
    intro a b hab u hu v hv
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
    exact fun e => hab (congrArg Prod.fst e)

theorem total_pairs (xs : List α) (ys : List β) (f : α × β → Rat) :
    total (pairs xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change total ((ys.map (Prod.mk a))++pairs xs ys) f = _
    rw [total_append,total_map,ih,total_cons]

theorem total_reindex [DecidableEq β] {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) (j : α → β) (inv : β → α)
    (im : ∀ x ∈ xs, j x ∈ ys) (pre : ∀ y ∈ ys, inv y ∈ xs)
    (left : ∀ x ∈ xs, inv (j x) = x) (right : ∀ y ∈ ys, j (inv y) = y)
    (f : β → Rat) : total xs (fun x => f (j x)) = total ys f := by
  have nd : (xs.map j).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hx
    intro a b ha hb ne eq
    exact ne (by rw [← left a ha, eq, left b hb])
  have h := (List.perm_ext_iff_of_nodup nd hy).mpr (fun y => by
    constructor
    · rintro h; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h; exact im x hx
    · intro h; exact List.mem_map.mpr ⟨inv y,pre y h,right y h⟩)
  exact (total_map xs j f).symm.trans (total_perm h f)

theorem divisor_product_sum (hc : Nat.Coprime x y) (px : 0 < x) (py : 0 < y)
    (f : Nat → Rat) :
    total (divisors (x*y)) f =
      total (divisors x) (fun a => total (divisors y) (fun b => f (a*b))) := by
  let ij := pairs (divisors x) (divisors y)
  let inv := fun d : Nat => (d.gcd x,d.gcd y)
  let j := fun ab : Nat × Nat => ab.1*ab.2
  have belongs {a b : Nat} : (a,b) ∈ ij ↔ a ∣ x ∧ b ∣ y := by
    simp [ij,mem_divisors px,mem_divisors py]
  have e := total_reindex (xs := ij) (ys := divisors (x*y))
    (pairs_nodup (divisors_nodup _) (divisors_nodup _)) (divisors_nodup _) j inv
    (fun (a,b) h => (mem_divisors (Nat.mul_pos px py)).mpr
      (Nat.mul_dvd_mul (belongs.mp h).1 (belongs.mp h).2))
    (fun d _ => belongs.mpr ⟨Nat.gcd_dvd_right .., Nat.gcd_dvd_right ..⟩)
    (fun (a,b) h => by
      obtain ⟨ha,hb⟩ := belongs.mp h
      have cb := (Nat.Coprime.coprime_dvd_right hb hc).symm
      have ca := Nat.Coprime.coprime_dvd_left ha hc
      exact Prod.ext ((cb.gcd_mul_right_cancel a).trans (Nat.gcd_eq_left ha))
        ((ca.gcd_mul_left_cancel b).trans (Nat.gcd_eq_left hb)))
    (fun d h => (hc.gcd_mul d).symm.trans
      (Nat.gcd_eq_left ((mem_divisors (Nat.mul_pos px py)).mp h))) f
  exact e.symm.trans (total_pairs _ _ _)

/-- Each outer divisor b₀ of m corresponds to k₀=m/b₀.  No coprimality
    condition is imposed on s and h/s. Summing these fibres sums all pairs. -/
theorem divisor_reallocation (hs : Smooth z h) (hr : Rough z m) (ph : 0 < h) (pm : 0 < m)
    (f : Nat → Rat) (mult : ∀ a b, Nat.gcd a b = 1 → f (a*b) = f a*f b)
    (Φ : Nat → Nat → Rat) :
    total (divisors (h*m)) (fun b => f b * Φ b ((h*m)/b)) =
    total (divisors m) (fun b₀ => f b₀ *
      total (divisors h) (fun s => f s * Φ (s*b₀) ((h/s)*(m/b₀)))) := by
  rw [divisor_product_sum (smooth_rough_coprime hs hr) ph pm, total_swap]
  apply total_congr
  intro b hb
  rw [← total_scale]
  apply total_congr
  intro s hh
  have sd := (mem_divisors ph).mp hh
  have bd := (mem_divisors pm).mp hb
  have cop := Nat.Coprime.coprime_dvd_left sd (Nat.Coprime.coprime_dvd_right bd
    (show Nat.Coprime h m from smooth_rough_coprime hs hr))
  have pos : 0 < s*b := Nat.mul_pos (Nat.pos_of_dvd_of_pos sd ph) (Nat.pos_of_dvd_of_pos bd pm)
  have prod : ((h/s)*(m/b))*(s*b) = h*m := by
    rw [Nat.mul_mul_mul_comm, Nat.div_mul_cancel sd, Nat.div_mul_cancel bd]
  have quot : h*m/(s*b) = (h/s)*(m/b) := by rw [← prod,Nat.mul_div_cancel _ pos]
  rw [quot,mult _ _ cop]
  grind


theorem rough_product (z a b : Nat) : Rough z (a*b) ↔ Rough z a ∧ Rough z b := by
  exact ⟨fun h => ⟨fun p hp hd => h p hp ((hp.dvd_mul).mpr (Or.inl hd)),
    fun p hp hd => h p hp ((hp.dvd_mul).mpr (Or.inr hd))⟩,
    fun ⟨u,v⟩ p hp hd => (hp.dvd_mul.mp hd).elim (u p hp) (v p hp)⟩

noncomputable def reallocatedWeight (z : Nat) (f : Nat → Rat) (Φ : Nat → Nat → Rat)
    (h k₀ b₀ : Nat) : Rat := by
  classical
  exact if Smooth z h ∧ Rough z k₀ ∧ Rough z b₀ then
    f b₀ * total (divisors h) (fun s => f s * Φ (s*b₀) ((h/s)*k₀)) else 0

/-- Literal global reindexing, for all positive pairs with bk≤X. An arbitrary
    finitely supported kernel can be covered by any sufficiently large X. -/
theorem F7 (X z : Nat) (f : Nat → Rat)
    (mult : ∀ a b, Nat.gcd a b = 1 → f (a*b) = f a*f b) (Φ : Nat → Nat → Rat) :
    total (upto X) (fun k => total (upto (X/k)) (fun b => f b * Φ b k)) =
    total (upto X) (fun h => total (upto (X/h)) (fun k₀ =>
      total (upto (X/h/k₀)) (reallocatedWeight z f Φ h k₀))) := by
  classical
  let F := fun h m => total (divisors m) (fun b => reallocatedWeight z f Φ h (m/b) b)
  have collect (h : Nat) :
      total (upto (X/h)) (F h) = total (upto (X/h)) (fun k₀ =>
        total (upto (X/h/k₀)) (reallocatedWeight z f Φ h k₀)) := hyperbola_sum ..
  rw [← total_congr (xs := upto X) (fun h _ => collect h),← hyperbola_sum,
    ← hyperbola_sum X F]
  apply total_congr
  intro q pq
  have qp := (mem_upto.mp pq).1
  obtain ⟨h,m,e,hs,hr,_,uniq⟩ := unique_smooth_rough_factorization z q qp
  have md : m ∣ q := e ▸ Nat.dvd_mul_left m h
  have hd : h ∣ q := e ▸ Nat.dvd_mul_right h m
  have mp := Nat.pos_of_dvd_of_pos md qp
  have hp := Nat.pos_of_dvd_of_pos hd qp
  have qm : q/m = h := by rw [e,Nat.mul_div_cancel _ mp]
  have fibre := divisor_reallocation hs hr hp mp f mult Φ
  rw [← e] at fibre
  have matched : F h m = total (divisors m) (fun b => f b*
      total (divisors h) (fun s => f s*Φ (s*b) ((h/s)*(m/b)))) := by
    apply total_congr
    intro b hb
    have d := (mem_divisors mp).mp hb
    have cond : Rough z (m/b) ∧ Rough z b := (rough_product ..).mp (by rwa [Nat.div_mul_cancel d])
    simp [reallocatedWeight,hs,cond.1,cond.2]
  rw [fibre,← matched]
  calc
    _ = total (divisors q) (fun b => if m = b then F h m else 0) := by
      rw [total_single _ (divisors_nodup _)]
      simp [(mem_divisors qp).mpr md]
    _ = _ := by
      apply total_congr
      intro b hb
      by_cases eq : m = b
      · subst b; simp [qm]
      · have bd := (mem_divisors qp).mp hb
        have bp := Nat.pos_of_dvd_of_pos bd qp
        have zero : total (divisors b) (fun _ => (0:Rat)) = 0 := by
          simpa [Rat.zero_mul] using total_scale (divisors b) (fun _ => (0:Rat)) 0
        simp only [eq,ite_false]
        apply zero.symm.trans
        apply total_congr
        intro c hc
        have cd := (mem_divisors bp).mp hc
        have no : ¬(Smooth z (q/b) ∧ Rough z (b/c) ∧ Rough z c) := by
          rintro ⟨s,rc,rc'⟩
          have ro := (rough_product z (b/c) c).mpr ⟨rc,rc'⟩
          rw [Nat.div_mul_cancel cd] at ro
          exact eq (uniq (q/b) b (Nat.div_mul_cancel bd).symm s ro).2
        simp [reallocatedWeight,no]

end MixedTermFordGRH
