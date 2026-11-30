import Sub120AlmostAllShort1Plus1.Harman

namespace Sub120AlmostAllShort1Plus1.Harman

abbrev DivisorTerm := Nat × Int
def attachPrime (p : Nat) (term : DivisorTerm) : DivisorTerm := (p.lcm term.1,-term.2)
def terms (upper : Bool) (D : Nat) : List Nat → List DivisorTerm
  | [] => [(1,1)]
  | p::ps =>
    if D < p then (if upper then [(1,1)] else [])
    else terms upper D ps ++ (terms (!upper) (D/p) ps).map (attachPrime p)

def eval (ts : List DivisorTerm) (n : Nat) :=
  (ts.map (fun t => if t.1 ∣ n then t.2 else 0)).sum

private theorem eval_append (ts us : List DivisorTerm) (n : Nat) :
    eval (ts++us) n = eval ts n + eval us n := by simp [eval]

private theorem eval_attach (ts : List DivisorTerm) (p n : Nat) :
    eval (ts.map (attachPrime p)) n = -(if p ∣ n then eval ts n else 0) := by
  induction ts with
  | nil => simp [eval]
  | cons t ts ih =>
    by_cases h : p ∣ n <;> by_cases d : t.1 ∣ n <;>
      simp [eval,attachPrime,Nat.lcm_dvd_iff,h,d] at * <;> omega

theorem envelope_expansion (ps : List Nat) (upper : Bool) (n D : Nat) :
    eval (terms upper D ps) n=envelope upper D n ps := by
  induction ps generalizing upper D with
  | nil => simp [eval,terms,envelope]
  | cons p ps ih =>
    by_cases stop : D<p
    · cases upper <;> simp [terms,envelope,stop,eval]
    · simp [terms,envelope,stop,eval_append,eval_attach,ih]; omega

theorem divisor_level (ps : List Nat) (upper : Bool) {D : Nat} (hd : 1≤D)
    (hp : ∀ p∈ps, 0<p) : ∀ t ∈ terms upper D ps, 0<t.1 ∧ t.1≤D := by
  induction ps generalizing D upper with
  | nil => simp [terms]; omega
  | cons p ps ih =>
    have pos := hp p (by simp)
    have tail := fun x (hx : x∈ps) => hp x (by simp [hx])
    intro t ht
    by_cases stop : D<p
    · cases upper <;> simp [terms,stop] at ht
      subst t; exact ⟨Nat.zero_lt_one,hd⟩
    · simp only [terms,stop,ite_false,List.mem_append,List.mem_map] at ht
      rcases ht with h|⟨s,hs,rfl⟩
      · exact ih upper hd tail t h
      · have dpos := (Nat.one_le_div_iff pos).mpr (show p≤D by omega)
        obtain ⟨spos,small⟩ := ih (!upper) dpos tail s hs
        have bound := Nat.le_trans (Nat.lcm_le_mul pos spos)
          (Nat.le_trans (Nat.mul_le_mul_left p small) (Nat.mul_div_le D p))
        exact ⟨Nat.lcm_pos pos spos,bound⟩

/-- At a cofactor with no tested divisor up to the row level the upper
envelope takes its value at 1, which is at least 1. -/
theorem invisible_upper (ps : List Nat) (D n : Nat) (primeSize : ∀ p∈ps, 1<p)
    (absent : ∀ p∈ps, p≤D → ¬p∣n) : 1 ≤ envelope true D n ps := by
  have nd (p : Nat) (hp : p∈ps) : ¬p∣1 := by
    intro h; have eq := Nat.eq_one_of_dvd_one h; have := primeSize p hp; omega
  have eq := envelope_local ps (D:=D) (n:=n) (r:=1) true (fun p hp h => by simp [absent p hp h,nd p hp])
  rw [eq]
  have a := (envelope_sandwich ps D 1).2
  have any : ps.any (fun p => decide (p ∣ 1)) = false := by
    apply Bool.eq_false_iff.mpr; intro hit
    obtain ⟨p,hp,yes⟩ := List.any_eq_true.mp hit
    exact nd p hp (of_decide_eq_true yes)
  simpa only [sift,any,Bool.false_eq_true,ite_false] using a

end Sub120AlmostAllShort1Plus1.Harman
