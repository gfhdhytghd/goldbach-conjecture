import MixedTermFordGRH.Arithmetic

namespace MixedTermFordGRH

def upto (Q : Nat) := (List.range Q).map Nat.succ

@[simp] theorem mem_upto {n Q : Nat} : n ∈ upto Q ↔ 0 < n ∧ n ≤ Q := by
  cases n <;> simp [upto,List.mem_map] <;> omega

theorem upto_nodup (Q : Nat) : (upto Q).Nodup :=
  List.nodup_range.map Nat.succ (fun _ _ h e => h (Nat.succ.inj e))

private theorem total_filter (xs : List Nat) (P : Nat → Bool) (f : Nat → Rat) :
    total (xs.filter P) f = total xs (fun x => if P x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : P x <;> simp [e,ih,Rat.zero_add]

theorem total_restrict {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup)
    (P : Nat → Prop) [DecidablePred P] (mem : ∀ n, n ∈ xs ↔ n ∈ ys ∧ P n)
    (f : Nat → Rat) : total xs f = total ys (fun n => if P n then f n else 0) := by
  have perm := (List.perm_ext_iff_of_nodup hx (hy.filter (fun n => decide (P n)))).mpr
    (fun n => by simpa using mem n)
  simpa using (total_perm perm f).trans (total_filter _ _ _)

private theorem divisor_row (hq : q ∈ upto Q) (F : Nat → Nat → Rat) :
    total (divisors q) (fun b => F (q/b) b) =
    total (upto Q) (fun ℓ => total (upto Q) (fun b => if b*ℓ = q then F ℓ b else 0)) := by
  obtain ⟨pq,bq⟩ := mem_upto.mp hq
  rw [total_swap]
  rw [total_restrict (divisors_nodup _) (upto_nodup Q) (fun b => b ∣ q) (fun b => by
    rw [mem_divisors pq,mem_upto]; exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h pq,
      Nat.le_trans (Nat.le_of_dvd pq h) bq⟩,h⟩, And.right⟩)]
  apply total_congr
  intro b hb
  have bp := (mem_upto.mp hb).1
  by_cases bd : b ∣ q
  · have mem : q/b ∈ upto Q := mem_upto.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd bd) pq,
      Nat.le_trans (Nat.div_le_self ..) bq⟩
    have eq := Nat.mul_div_cancel' bd
    calc
      _ = total (upto Q) (fun ℓ => if q/b = ℓ then F (q/b) b else 0) := by
        rw [total_single _ (upto_nodup _)]; simp [mem,bd]
      _ = _ := by
        apply total_congr; intro ℓ _
        by_cases h : q/b = ℓ
        · subst ℓ; simp [eq]
        · have hn : b*ℓ ≠ q := fun e => h (e ▸ (Nat.mul_div_cancel_left ℓ bp))
          simp [h,hn]
  · have zero : total (upto Q) (fun _ => (0 : Rat)) = 0 := by
      simpa [Rat.zero_mul] using total_scale (upto Q) (fun _ => (0 : Rat)) 0
    simp only [bd,ite_false]
    apply zero.symm.trans
    apply total_congr; intro ℓ _
    simp [show b*ℓ ≠ q from fun e => bd ⟨_,e.symm⟩]

theorem hyperbola_sum (Q : Nat) (F : Nat → Nat → Rat) :
    total (upto Q) (fun q => total (divisors q) (fun b => F (q/b) b)) =
      total (upto Q) (fun ℓ => total (upto (Q/ℓ)) (F ℓ)) := by
  rw [total_congr (fun q hq => divisor_row hq F),total_swap]
  apply total_congr; intro ℓ hl
  rw [total_swap]
  have lp := (mem_upto.mp hl).1
  rw [total_restrict (upto_nodup (Q/ℓ)) (upto_nodup Q) (fun b => b*ℓ ≤ Q) (fun b => by
    simp only [mem_upto,Nat.le_div_iff_mul_le lp]
    exact ⟨fun ⟨h,u⟩ => ⟨⟨h,Nat.le_trans (Nat.le_mul_of_pos_right b lp) u⟩,u⟩,
      fun ⟨⟨h,_⟩,u⟩ => ⟨h,u⟩⟩)]
  apply total_congr; intro b hb
  have bp := (mem_upto.mp hb).1
  rw [total_single _ (upto_nodup _)]
  simp [Nat.mul_pos bp lp]

end MixedTermFordGRH
