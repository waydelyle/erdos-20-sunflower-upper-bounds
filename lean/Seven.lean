import Std

/- Finite form of Erdos 20. Lean 4.36.0, standard library only.
   Secondary 262-triple 7-petal reference construction only; superseded as a
   lower bound by Doruk Cetin's 266-triple family verified in lean/Cetin.lean.
   Members are strictly increasing lists, so list equality represents set equality.
   C is an arbitrary predicate on points, including the empty predicate. -/
namespace Seven
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
abbrev Edge := List Nat
abbrev Family := List Edge

def Sunflower (L : Family) (C : Nat → Prop) : Prop :=
  L.Nodup ∧ (∀ e ∈ L, ∀ x, C x → x ∈ e) ∧
    L.Pairwise (fun e f => ∀ x, x ∈ e → x ∈ f → C x)

def F : Family := [
  [0, 1, 8], [0, 1, 12], [0, 1, 13], [0, 1, 14], [0, 1, 15], [0, 1, 16],
  [0, 2, 4], [0, 2, 7], [0, 2, 10], [0, 2, 12], [0, 2, 13], [0, 2, 14],
  [0, 4, 5], [0, 4, 8], [0, 4, 13], [0, 4, 15], [0, 4, 16], [0, 5, 7],
  [0, 5, 10], [0, 5, 12], [0, 5, 14], [0, 5, 16], [0, 7, 11], [0, 7, 13],
  [0, 7, 15], [0, 7, 16], [0, 8, 10], [0, 8, 13], [0, 8, 15], [0, 8, 16],
  [0, 10, 12], [0, 10, 14], [0, 10, 15], [0, 11, 12], [0, 11, 13], [0, 11, 14],
  [0, 11, 15], [0, 11, 16], [0, 12, 14], [1, 2, 9], [1, 2, 12], [1, 2, 13],
  [1, 2, 14], [1, 2, 15], [1, 2, 16], [1, 3, 5], [1, 3, 8], [1, 3, 11],
  [1, 3, 13], [1, 3, 14], [1, 3, 15], [1, 5, 6], [1, 5, 9], [1, 5, 12],
  [1, 5, 14], [1, 5, 16], [1, 6, 8], [1, 6, 11], [1, 6, 13], [1, 6, 15],
  [1, 6, 16], [1, 8, 12], [1, 8, 14], [1, 8, 16], [1, 9, 11], [1, 9, 12],
  [1, 9, 14], [1, 9, 16], [1, 11, 12], [1, 11, 13], [1, 11, 15], [1, 13, 15],
  [2, 3, 10], [2, 3, 12], [2, 3, 13], [2, 3, 14], [2, 3, 15], [2, 3, 16],
  [2, 4, 6], [2, 4, 9], [2, 4, 12], [2, 4, 14], [2, 4, 15], [2, 6, 7],
  [2, 6, 10], [2, 6, 13], [2, 6, 15], [2, 6, 16], [2, 7, 9], [2, 7, 12],
  [2, 7, 14], [2, 7, 16], [2, 9, 13], [2, 9, 15], [2, 9, 16], [2, 10, 13],
  [2, 10, 15], [2, 10, 16], [2, 12, 14], [3, 4, 11], [3, 4, 12], [3, 4, 13],
  [3, 4, 14], [3, 4, 15], [3, 4, 16], [3, 5, 7], [3, 5, 10], [3, 5, 12],
  [3, 5, 13], [3, 5, 15], [3, 7, 8], [3, 7, 11], [3, 7, 12], [3, 7, 14],
  [3, 7, 16], [3, 8, 10], [3, 8, 13], [3, 8, 15], [3, 8, 16], [3, 10, 12],
  [3, 10, 14], [3, 10, 16], [3, 11, 12], [3, 11, 14], [3, 11, 16], [3, 13, 15],
  [4, 5, 12], [4, 5, 13], [4, 5, 14], [4, 5, 15], [4, 5, 16], [4, 6, 8],
  [4, 6, 11], [4, 6, 12], [4, 6, 13], [4, 6, 14], [4, 8, 9], [4, 8, 13],
  [4, 8, 15], [4, 8, 16], [4, 9, 11], [4, 9, 12], [4, 9, 14], [4, 9, 16],
  [4, 11, 13], [4, 11, 15], [4, 11, 16], [4, 12, 14], [5, 6, 12], [5, 6, 13],
  [5, 6, 14], [5, 6, 15], [5, 6, 16], [5, 7, 9], [5, 7, 13], [5, 7, 14],
  [5, 7, 15], [5, 9, 10], [5, 9, 12], [5, 9, 14], [5, 9, 16], [5, 10, 13],
  [5, 10, 15], [5, 10, 16], [5, 13, 15], [6, 7, 12], [6, 7, 13], [6, 7, 14],
  [6, 7, 15], [6, 7, 16], [6, 8, 10], [6, 8, 12], [6, 8, 14], [6, 8, 15],
  [6, 10, 11], [6, 10, 13], [6, 10, 15], [6, 10, 16], [6, 11, 12], [6, 11, 14],
  [6, 11, 16], [6, 12, 14], [7, 8, 12], [7, 8, 13], [7, 8, 14], [7, 8, 15],
  [7, 8, 16], [7, 9, 11], [7, 9, 12], [7, 9, 13], [7, 9, 15], [7, 11, 12],
  [7, 11, 14], [7, 11, 16], [7, 13, 15], [8, 9, 12], [8, 9, 13], [8, 9, 14],
  [8, 9, 15], [8, 9, 16], [8, 10, 12], [8, 10, 13], [8, 10, 14], [8, 12, 14],
  [9, 10, 12], [9, 10, 13], [9, 10, 14], [9, 10, 15], [9, 10, 16], [9, 11, 13],
  [9, 11, 14], [9, 11, 15], [9, 13, 15], [10, 11, 12], [10, 11, 13], [10, 11, 14],
  [10, 11, 15], [10, 11, 16], [10, 12, 14], [11, 13, 15], [17, 18, 19], [17, 18, 20],
  [17, 18, 21], [17, 18, 22], [17, 18, 23], [17, 18, 24], [17, 19, 20], [17, 19, 21],
  [17, 19, 22], [17, 19, 23], [17, 19, 24], [17, 20, 21], [17, 20, 22], [17, 20, 23],
  [17, 20, 24], [17, 21, 22], [17, 21, 23], [17, 21, 24], [17, 22, 23], [17, 22, 24],
  [17, 23, 24], [17, 25, 26], [17, 25, 27], [17, 25, 28], [17, 25, 29], [17, 25, 30],
  [17, 25, 31], [17, 26, 27], [17, 26, 28], [17, 26, 29], [17, 26, 30], [17, 26, 31],
  [17, 27, 28], [17, 27, 29], [17, 27, 30], [17, 27, 31], [17, 28, 29], [17, 28, 30],
  [17, 28, 31], [17, 29, 30], [17, 29, 31], [17, 30, 31]
]
def points := List.range 32
def link (x : Nat) := F.filter (fun e => e.contains x)
def supports : Family := [
  [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16],
  [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16],
  [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16],
  [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16],
  [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16],
  [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16],
  [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16],
  [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16],
  [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16],
  [1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16],
  [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16],
  [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [18, 19, 20, 21, 22, 23, 24],
  [17],
  [17],
  [17],
  [17],
  [17],
  [17],
  [17],
  [17],
  [17],
  [17],
  [17],
  [17],
  [17],
  [17]
]

theorem size : F.length = 262 := by decide +kernel
theorem distinct : F.Nodup := by decide +kernel
theorem uniform : ∀ e ∈ F, e.length = 3 ∧ e.Pairwise (· < ·) ∧ ∀ x ∈ e, x ∈ points := by
  decide +kernel

def codegOK (L : Family) (x : Nat) : Bool :=
  points.all fun y => y == x || (L.filter (fun e => e.contains y)).length ≤ 6

theorem pairs : (points.all fun x => codegOK (link x) x) = true := by
  decide +kernel

def takeIn (U e : Edge) := e.filter (fun v => U.contains v)
def fits (L : Family) (U V : Edge) (a b : Nat) : Bool :=
  L.all fun e => a ≤ (takeIn U e).length || b ≤ (takeIn V e).length

def left (x : Nat) := supports[x]?.getD []
def right (x : Nat) := if x == 17 then [25,26,27,28,29,30,31] else []
def cost (x : Nat) := if x < 18 then 2 else 1

theorem singles : (points.all fun x =>
    fits (link x) (left x) (right x) (cost x) 2 &&
    !(left x).contains x && !(right x).contains x &&
    ((left x).length / cost x + (right x).length / 2 ≤ 6)) = true := by
  decide +kernel
theorem empty : fits F (List.range 17) [17] 3 1 = true := by decide +kernel

-- Outside the core no vertex can be used twice.
theorem capacity {L : Family} {C : Nat → Prop} (U : Edge)
    (out : ∀ x ∈ U, ¬ C x) (sub : L ⊆ F)
    (pw : L.Pairwise (fun e f => ∀ x, x ∈ e → x ∈ f → C x)) :
    (L.flatMap (takeIn U)).length ≤ U.length := by
  have mem {x : Nat} {e : Edge} (h : x ∈ takeIn U e) : x ∈ e ∧ x ∈ U := by
    simpa only [takeIn, List.mem_filter, List.contains_iff_mem] using h
  have nd : (L.flatMap (takeIn U)).Nodup := by
    induction L with
    | nil => simp
    | cons e t ih =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp pw
      have ne : e.Nodup := ((uniform e (sub (by simp))).2.1).imp (fun h => Nat.ne_of_lt h)
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨ne.sublist List.filter_sublist, ih (fun _ h => sub (by simp [h])) tail, ?_⟩
      intro x hx y hy eq
      subst y
      obtain ⟨f,hf,hxf⟩ := List.mem_flatMap.mp hy
      exact out x (mem hx).2 (head f hf x (mem hx).1 (mem hxf).1)
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hx
  exact (mem he).2

-- Assign each member to either of two budgets.
theorem budget {L : Family} {U V : Edge} {a b : Nat}
    (ok : fits L U V a b = true) :
    ∃ i j : Nat, L.length = i + j ∧
      i * a ≤ (L.flatMap (takeIn U)).length ∧
      j * b ≤ (L.flatMap (takeIn V)).length := by
  induction L with
  | nil => exact ⟨0,0,by simp⟩
  | cons e t ih =>
    simp only [fits,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,j,ij,hi,hj⟩ := ih ok.2
    rcases ok.1 with h|h
    · refine ⟨i+1,j,?_⟩
      simp only [List.length_cons,List.flatMap_cons,List.length_append,Nat.add_mul,Nat.one_mul]
      omega
    · refine ⟨i,j+1,?_⟩
      simp only [List.length_cons,List.flatMap_cons,List.length_append,Nat.add_mul,Nat.one_mul]
      omega

theorem bound {L W : Family} {C : Nat → Prop} {U V : Edge} {a b : Nat}
    (sub : L ⊆ F) (sf : Sunflower L C) (sw : L ⊆ W)
    (hu : ∀ x ∈ U, ¬ C x) (hv : ∀ x ∈ V, ¬ C x)
    (ha : 0 < a) (hb : 0 < b) (ok : fits W U V a b = true) :
    L.length ≤ U.length / a + V.length / b := by
  have h : fits L U V a b = true :=
    List.all_eq_true.mpr fun e he => List.all_eq_true.mp ok e (sw he)
  obtain ⟨i,j,ij,hi,hj⟩ := budget h
  rw [ij]
  exact Nat.add_le_add
    ((Nat.le_div_iff_mul_le ha).mpr (Nat.le_trans hi (capacity U hu sub sf.2.2)))
    ((Nat.le_div_iff_mul_le hb).mpr (Nat.le_trans hj (capacity V hv sub sf.2.2)))

theorem no_seven (L : Family) (C : Nat → Prop) (sub : L ⊆ F)
    (sf : Sunflower L C) : L.length ≤ 6 := by
  by_cases pos : 0 < L.length
  · obtain ⟨e,he⟩ := List.exists_mem_of_length_pos pos
    have inP : ∀ x, C x → x ∈ points := fun x hx =>
      (uniform e (sub he)).2.2 x (sf.2.1 e he x hx)
    by_cases nonempty : ∃ x, C x
    · obtain ⟨x,hx⟩ := nonempty
      have sx : L ⊆ link x := fun f hf => List.mem_filter.mpr
        ⟨sub hf, List.contains_iff_mem.mpr (sf.2.1 f hf x hx)⟩
      by_cases two : ∃ y, C y ∧ y ≠ x
      · obtain ⟨y,hy,ne⟩ := two
        have h := List.all_eq_true.mp (List.all_eq_true.mp pairs x (inP x hx)) y (inP y hy)
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        have sc : L ⊆ (link x).filter (fun f => f.contains y) := fun f hf =>
          List.mem_filter.mpr ⟨sx hf,List.contains_iff_mem.mpr (sf.2.1 f hf y hy)⟩
        exact Nat.le_trans (sf.1.length_le_of_subset sc) (h.resolve_left ne)
      · have h := List.all_eq_true.mp singles x (inP x hx)
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        have outside (U : Edge) (hn : U.contains x = false) : ∀ y ∈ U, ¬ C y := by
          intro y hy cy
          have eq : y = x := Classical.byContradiction fun ne => two ⟨y,cy,ne⟩
          subst y
          simp [hy] at hn
        have hc : 0 < cost x := by unfold cost; split <;> decide
        exact Nat.le_trans (bound sub sf sx (outside _ h.1.1.2) (outside _ h.1.2)
          hc (by decide : 0 < 2) h.1.1.1) h.2
    · have out (U : Edge) : ∀ x ∈ U, ¬ C x := fun x _ hx => nonempty ⟨x,hx⟩
      exact Nat.le_trans (bound sub sf sub (out _) (out _)
        (by decide : 0 < 3) (by decide : 0 < 1) empty) (by decide)
  · omega

theorem witness : ∃ A : Family, A.length = 262 ∧ A.Nodup ∧
    (∀ e ∈ A, e.length = 3 ∧ e.Pairwise (· < ·) ∧ ∀ x ∈ e, x ∈ points) ∧
    ∀ L : Family, ∀ C : Nat → Prop, L ⊆ A → Sunflower L C → L.length ≤ 6 :=
  ⟨F, size, distinct, uniform, no_seven⟩

#print axioms witness
end Seven
