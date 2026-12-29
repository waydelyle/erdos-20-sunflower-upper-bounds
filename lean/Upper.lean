import Std
/- Arithmetic certificate for the three bounds in paper/proof.md.
   The matching and graph reductions are proved in that note.
   All weights have been multiplied by six. -/
namespace TripleBounds

-- The two rows count triples joining the two noncentral points
-- of a heavy block to the three points of a light block.
structure Row where
  a : Nat
  b : Nat
  c : Nat

def Row.total (r : Row) := r.a + r.b + r.c
def Row.cap (r : Row) (d : Nat) := r.a ≤ d ∧ r.b ≤ d ∧ r.c ≤ d
def excludes (r t : Row) : Prop :=
  (2 ≤ r.a → t.b + t.c = 0) ∧ (2 ≤ r.b → t.a + t.c = 0) ∧
  (2 ≤ r.c → t.a + t.b = 0)

theorem matrix (d : Nat) (r t : Row) (lo : 4 ≤ d) (hi : d ≤ 6)
    (hr : r.cap d) (ht : t.cap d) (rt : excludes r t) (tr : excludes t r)
    (s : Nat)
    (small : 0 < s → r.b ≤ 3 ∧ r.c ≤ 3 ∧ t.b ≤ 3 ∧ t.c ≤ 3)
    (large : 2*d+2 < s → r.cap 1 ∧ t.cap 1) :
    r.total + t.total ≤
      if s = 0 then 3*d else if 2*d+2 < s then 6 else d+6 := by
  unfold Row.total
  simp only [excludes,Row.cap] at *
  split
  · omega
  · split <;> omega

def fee (d s : Nat) := if s = 0 then 3*d else if 2*d+2 < s then 6 else d+6

-- A light vertex has s residue edges, r edges entirely inside T
-- in its link, and degree deficit z. Dense links for even d
-- obey the cut bound proved by Tutte-Berge in proof.md.
theorem local4 (s r z : Nat) (inside : 1 ≤ r)
    (cut : z < 2 → 8 ≤ z+s+r) :
    49 ≤ 7*(3*z+r)+6*s := by
  omega
theorem star4 (s r z : Nat) (inside : 1 ≤ r)
    (cut : z < 2 → 8 ≤ z+s+r)
    (cap : s ≤ 4) (full : z = 0 → s ≤ 1) : 6 ≤ 3*z+r := by
  omega
theorem local6 (s r z : Nat) (inside : 1 ≤ r)
    (cut : z < 3 → 18 ≤ z+s+r) (cap : s ≤ 14) :
    70 ≤ 7*(3*z+r)+3*s := by
  omega
theorem star6 (s r z : Nat) (inside : 1 ≤ r)
    (cut : z < 3 → 18 ≤ z+s+r) (cap : s ≤ 6) : 10 ≤ 3*z+r := by
  omega

def penalty (d s : Nat) :=
  if d = 4 then (if s ≤ 10 then 13 else 18)
  else if d = 6 then (if s ≤ 14 then 24 else 30)
  else 3

theorem block4 {s p : Nat} (low : s ≤ 10 → 147 ≤ 7*p + 6*s)
    (high : 10 < s → 18 ≤ p) : penalty 4 s ≤ p := by
  simp [penalty]
  split <;> omega
theorem block6 {s p : Nat} (low : s ≤ 14 → 210 ≤ 7*p + 3*s)
    (high : 14 < s → 30 ≤ p) : penalty 6 s ≤ p := by
  simp [penalty]
  split <;> omega

structure Light where
  s : Nat
  q : Nat
  p : Nat

def valid (d h : Nat) (b : Light) :=
  b.s ≤ 3*d ∧ b.q ≤ h * fee d b.s ∧ penalty d b.s ≤ b.p

def limit (d h : Nat) :=
  ((List.range (3*d+1)).map fun s => 3*s+h*fee d s - penalty d s).foldl max 0

theorem le_max (x : Nat) (L : List Nat) (seed : Nat) (m : x ∈ L ∨ x ≤ seed) :
    x ≤ L.foldl max seed := by
  induction L generalizing seed with
  | nil => simpa using m
  | cons y t ih =>
    simp only [List.mem_cons] at m
    apply ih
    by_cases h : x ∈ t
    · exact Or.inl h
    · simp only [h, or_false] at m; right; omega

def charges (L : List Light) := (L.map fun b => 3*b.s+b.q).sum
def losses (L : List Light) := (L.map fun b => b.p).sum

theorem total {d h : Nat} {L : List Light} (ok : ∀ p ∈ L, valid d h p) :
    charges L ≤ L.length * limit d h + losses L := by
  induction L with
  | nil => simp [charges]
  | cons p t ih =>
    have step := ih (fun q hq => ok q (by simp [hq]))
    obtain ⟨hs,hq,hp⟩ := ok p (by simp)
    have top : 3*p.s+h*fee d p.s-penalty d p.s ≤ limit d h :=
      le_max _ _ _ (Or.inl (List.mem_map.mpr ⟨p.s,List.mem_range.mpr (by omega),rfl⟩))
    simp only [charges,losses,List.map_cons,List.sum_cons,List.length_cons,
      Nat.add_mul,Nat.one_mul] at *
    omega

def table (d D c B : Nat) : Bool :=
  (List.range (d+1)).all fun h =>
    (List.range (d+1-h)).all fun l =>
      8*h*D + 9*l*D + 2*h*c + l*limit d h < 6*(B+1) + 2*h

theorem five : table 4 20 14 134 = true := by decide +kernel
theorem six : table 5 27 22 237 = true := by decide +kernel
theorem seven : table 6 42 33 416 = true := by decide +kernel

-- W bounds weighted incidences at maximum degree, R counts heavy residues.
-- The inequalities are justified combinatorially in proof.md.
theorem conclude {d D c B h R W n : Nat} {L : List Light}
    (tab : table d D c B = true)
    (blocks : h + L.length ≤ d)
    (res : R ≤ h*c)
    (ok : ∀ p ∈ L, valid d h p)
    (degrees : W ≤ 8*h*D + 9*L.length*D)
    (account : 6*n + 2*h + losses L ≤ W + 2*R + charges L) :
    n ≤ B := by
  have row := List.all_eq_true.mp tab h (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row L.length (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at cell
  rw [Nat.mul_assoc 2 h c] at cell
  have budget := total ok
  omega

#print axioms conclude
#print axioms matrix
#print axioms five
#print axioms six
#print axioms seven
end TripleBounds
