import Std

/- Finite form of Erdos 20. Lean 4.36.0, standard library only.
   Members are strictly increasing lists, so list equality represents set equality.
   C is an arbitrary predicate on points, including the empty predicate. -/
-- Data by Doruk Çetin, https://doi.org/10.5281/zenodo.25758084 (CC BY 4.0).
namespace Cetin
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
abbrev Edge := List Nat
abbrev Family := List Edge

def Sunflower (L : Family) (C : Nat → Prop) : Prop :=
  L.Nodup ∧ (∀ e ∈ L, ∀ x, C x → x ∈ e) ∧
    L.Pairwise (fun e f => ∀ x, x ∈ e → x ∈ f → C x)

def F : Family := [
  [0, 1, 2], [0, 1, 3], [0, 1, 9], [0, 1, 10], [0, 1, 11], [0, 1, 13],
  [0, 2, 3], [0, 2, 5], [0, 2, 7], [0, 2, 9], [0, 2, 12], [0, 3, 6],
  [0, 3, 10], [0, 3, 11], [0, 3, 12], [0, 4, 5], [0, 4, 6], [0, 4, 7],
  [0, 4, 8], [0, 4, 10], [0, 4, 12], [0, 5, 6], [0, 5, 8], [0, 5, 11],
  [0, 5, 13], [0, 6, 8], [0, 6, 12], [0, 6, 13], [0, 7, 10], [0, 7, 11],
  [0, 7, 12], [0, 7, 13], [0, 8, 9], [0, 8, 11], [0, 8, 12], [0, 9, 10],
  [0, 9, 11], [0, 9, 13], [0, 10, 13], [1, 2, 4], [1, 2, 8], [1, 2, 9],
  [1, 2, 10], [1, 2, 11], [1, 3, 4], [1, 3, 5], [1, 3, 8], [1, 3, 11],
  [1, 3, 12], [1, 4, 5], [1, 4, 9], [1, 4, 12], [1, 4, 13], [1, 5, 6],
  [1, 5, 8], [1, 5, 12], [1, 5, 13], [1, 6, 7], [1, 6, 8], [1, 6, 9],
  [1, 6, 10], [1, 6, 12], [1, 7, 8], [1, 7, 10], [1, 7, 11], [1, 7, 12],
  [1, 7, 13], [1, 8, 10], [1, 9, 11], [1, 9, 13], [1, 10, 11], [1, 12, 13],
  [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 3, 9], [2, 4, 6],
  [2, 4, 7], [2, 4, 10], [2, 4, 11], [2, 5, 7], [2, 5, 11], [2, 5, 12],
  [2, 5, 13], [2, 6, 8], [2, 6, 9], [2, 6, 12], [2, 6, 13], [2, 7, 10],
  [2, 7, 11], [2, 8, 9], [2, 8, 10], [2, 8, 12], [2, 8, 13], [2, 9, 10],
  [2, 10, 13], [2, 11, 12], [2, 11, 13], [2, 12, 13], [3, 4, 6], [3, 4, 7],
  [3, 4, 10], [3, 4, 13], [3, 5, 7], [3, 5, 8], [3, 5, 9], [3, 5, 10],
  [3, 6, 7], [3, 6, 11], [3, 6, 13], [3, 7, 8], [3, 7, 9], [3, 8, 11],
  [3, 8, 12], [3, 8, 13], [3, 9, 10], [3, 9, 12], [3, 9, 13], [3, 10, 11],
  [3, 10, 12], [3, 11, 13], [3, 12, 13], [4, 5, 9], [4, 5, 10], [4, 5, 11],
  [4, 5, 13], [4, 6, 8], [4, 6, 9], [4, 6, 12], [4, 7, 8], [4, 7, 9],
  [4, 7, 11], [4, 8, 9], [4, 8, 11], [4, 8, 13], [4, 9, 12], [4, 10, 11],
  [4, 10, 13], [4, 11, 12], [4, 12, 13], [5, 6, 8], [5, 6, 10], [5, 6, 11],
  [5, 6, 12], [5, 7, 9], [5, 7, 10], [5, 7, 11], [5, 7, 13], [5, 8, 9],
  [5, 8, 10], [5, 9, 11], [5, 9, 12], [5, 10, 12], [5, 12, 13], [6, 7, 8],
  [6, 7, 9], [6, 7, 10], [6, 7, 13], [6, 9, 10], [6, 9, 11], [6, 10, 11],
  [6, 10, 13], [6, 11, 12], [6, 11, 13], [7, 8, 9], [7, 8, 12], [7, 9, 12],
  [7, 10, 12], [7, 11, 13], [7, 12, 13], [8, 9, 13], [8, 10, 11], [8, 10, 12],
  [8, 10, 13], [8, 11, 12], [8, 11, 13], [9, 10, 12], [9, 10, 13], [9, 11, 12],
  [9, 11, 13], [10, 11, 12], [14, 15, 16], [14, 15, 17], [14, 15, 18], [14, 15, 19],
  [14, 15, 20], [14, 15, 21], [14, 16, 17], [14, 16, 18], [14, 16, 19], [14, 16, 20],
  [14, 16, 21], [14, 17, 18], [14, 17, 19], [14, 17, 20], [14, 17, 21], [14, 18, 19],
  [14, 18, 20], [14, 18, 21], [14, 19, 20], [14, 19, 21], [14, 20, 21], [14, 22, 23],
  [14, 22, 24], [14, 22, 25], [14, 22, 26], [14, 22, 27], [14, 22, 28], [14, 23, 24],
  [14, 23, 25], [14, 23, 26], [14, 23, 27], [14, 23, 28], [14, 24, 25], [14, 24, 26],
  [14, 24, 27], [14, 24, 28], [14, 25, 26], [14, 25, 27], [14, 25, 28], [14, 26, 27],
  [14, 26, 28], [14, 27, 28], [29, 30, 31], [29, 30, 32], [29, 30, 33], [29, 30, 34],
  [29, 30, 35], [29, 30, 36], [29, 31, 32], [29, 31, 33], [29, 31, 34], [29, 31, 35],
  [29, 31, 36], [29, 32, 33], [29, 32, 34], [29, 32, 35], [29, 32, 36], [29, 33, 34],
  [29, 33, 35], [29, 33, 36], [29, 34, 35], [29, 34, 36], [29, 35, 36], [29, 37, 38],
  [29, 37, 39], [29, 37, 40], [29, 37, 41], [29, 37, 42], [29, 37, 43], [29, 38, 39],
  [29, 38, 40], [29, 38, 41], [29, 38, 42], [29, 38, 43], [29, 39, 40], [29, 39, 41],
  [29, 39, 42], [29, 39, 43], [29, 40, 41], [29, 40, 42], [29, 40, 43], [29, 41, 42],
  [29, 41, 43], [29, 42, 43]
]
def points := List.range 44
def link (x : Nat) := F.filter (fun e => e.contains x)
def supports : Family := [
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [15, 16, 17, 18, 19, 20, 21],
  [14],
  [14],
  [14],
  [14],
  [14],
  [14],
  [14],
  [14],
  [14],
  [14],
  [14],
  [14],
  [14],
  [14],
  [30, 31, 32, 33, 34, 35, 36],
  [29],
  [29],
  [29],
  [29],
  [29],
  [29],
  [29],
  [29],
  [29],
  [29],
  [29],
  [29],
  [29],
  [29]
]

theorem size : F.length = 266 := by decide +kernel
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
def right (x : Nat) := if x == 14 then [22,23,24,25,26,27,28] else if x == 29 then [37,38,39,40,41,42,43] else []
def cost (x : Nat) := if x ≤ 14 || x == 29 then 2 else 1

theorem singles : (points.all fun x =>
    fits (link x) (left x) (right x) (cost x) 2 &&
    !(left x).contains x && !(right x).contains x &&
    ((left x).length / cost x + (right x).length / 2 ≤ 6)) = true := by
  decide +kernel
theorem empty : fits F (List.range 14) [14,29] 3 1 = true := by decide +kernel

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

theorem witness : ∃ A : Family, A.length = 266 ∧ A.Nodup ∧
    (∀ e ∈ A, e.length = 3 ∧ e.Pairwise (· < ·) ∧ ∀ x ∈ e, x ∈ points) ∧
    ∀ L : Family, ∀ C : Nat → Prop, L ⊆ A → Sunflower L C → L.length ≤ 6 :=
  ⟨F, size, distinct, uniform, no_seven⟩

#print axioms witness
end Cetin
