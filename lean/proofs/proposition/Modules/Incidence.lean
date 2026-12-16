import ReflectionTable

namespace Cell120.Vect

def chamberNormals : List Vect :=
  [((-1,0),(1,0),(-1,0),(-1,0)), ((-1,0),(1,0),(1,0),(1,0)),
    ((1,0),(-1,0),(1,0),(-1,0)), ((1,0),(1,-1),(0,-1),(0,0))]

def chamberInterior : Vect := ((6,0),(7,0),(1,0),(-1,0))

def flipThird : Vect := ((0,0),(0,0),(2,0),(0,0))
def flipFourth : Vect := ((0,0),(0,0),(0,0),(2,0))

def reflectionNormals : List Vect := chamberNormals ++ [flipThird, swapNormal, flipFourth]

def inChamber (x : Vect) : Bool :=
  chamberNormals.all fun n => (dot n x).nonneg

theorem root_chamber : rootList.filter inChamber = [activeRoots 3] := by decide +kernel

theorem vertex_chamber : vertexList.filter inChamber = [seed] := by decide +kernel

theorem interior_check :
    (chamberNormals.all fun n => !(dot n chamberInterior).neg.nonneg) = true := by decide +kernel

theorem norm_check :
    (reflectionNormals.all fun n => dot n n == (4,0)) = true := by decide +kernel

/-- The tables record the indices of the reflected points in the same coordinate list.
    Each row is checked before it can be used to infer membership. -/
def checkRows (table : Array Vect) (n : Vect) : List Vect → List ℕ → Bool
  | [], [] => true
  | x :: xs, i :: is =>
    (dot n x).isEven && (table[i]? == some (reflect n x)) && checkRows table n xs is
  | _, _ => false

theorem checkRows_spec {table : Array Vect} {n v : Vect} {xs : List Vect} {is : List ℕ}
    (h : checkRows table n xs is = true) (hv : v ∈ xs) :
    (dot n v).isEven = true ∧ reflect n v ∈ table.toList := by
  induction xs generalizing is with
  | nil => simp at hv
  | cons x xs ih =>
    cases is with
    | nil => simp [checkRows] at h
    | cons i is =>
      simp only [checkRows, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · obtain ⟨hi, hi'⟩ := Array.getElem?_eq_some_iff.mp h.1.2
        exact ⟨h.1.1, Array.mem_def.mp (hi' ▸ Array.getElem_mem hi)⟩
      · exact ih h.2 hv

def rootIndices : List (List ℕ) :=
  [rootIndices0, rootIndices1, rootIndices2, rootIndices3, rootIndices4, rootIndices5, rootIndices6]
def vertexIndices : List (List ℕ) :=
  [vertexIndices0, vertexIndices1, vertexIndices2, vertexIndices3,
    vertexIndices4, vertexIndices5, vertexIndices6]

def rowPairs (indices : List (List ℕ)) :=
  reflectionNormals.zip indices

theorem rowPairs_normals (indices : List (List ℕ))
    (hl : indices.length = reflectionNormals.length) {n : Vect}
    (hn : n ∈ reflectionNormals) : ∃ row, (n, row) ∈ rowPairs indices := by
  unfold rowPairs
  generalize reflectionNormals = l at hn hl ⊢
  induction l generalizing indices with
  | nil => simp at hn
  | cons a l ih =>
    cases indices with
    | nil => simp at hl
    | cons b indices =>
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ⟨b, by simp⟩
      · obtain ⟨row, hr⟩ := ih indices hn (by simpa using hl)
        exact ⟨row, by simp [hr]⟩

theorem roots_reflection_check :
    ((rowPairs rootIndices).all fun (n, row) => checkRows rootTable n rootTable.toList row) =
    true := by decide +kernel

theorem vertices_reflection_check :
    ((rowPairs vertexIndices).all fun (n, row) => checkRows vertexTable n vertexTable.toList row) =
    true := by decide +kernel

theorem root_reflect {n v : Vect} (hn : n ∈ reflectionNormals) (hv : v ∈ rootList) :
    (dot n v).isEven = true ∧ reflect n v ∈ rootList := by
  obtain ⟨row, hr⟩ := rowPairs_normals rootIndices (by decide) hn
  change v ∈ rootTable.toList at hv
  change _ ∧ _ ∈ rootTable.toList
  exact checkRows_spec (List.all_eq_true.mp roots_reflection_check (n,row) hr) hv

theorem vertex_reflect {n v : Vect} (hn : n ∈ reflectionNormals) (hv : v ∈ vertexList) :
    (dot n v).isEven = true ∧ reflect n v ∈ vertexList := by
  obtain ⟨row, hr⟩ := rowPairs_normals vertexIndices (by decide) hn
  change v ∈ vertexTable.toList at hv
  change _ ∧ _ ∈ vertexTable.toList
  exact checkRows_spec (List.all_eq_true.mp vertices_reflection_check (n,row) hr) hv

theorem active_at_seed_check (i : Fin 4) : dot (activeRoots i) seed = bound := by
  fin_cases i <;> decide +kernel

theorem active_roots_mem (i : Fin 4) : rootList.contains (activeRoots i) = true := by
  fin_cases i <;> decide +kernel

theorem neighbors_mem (i : Fin 4) : vertexList.contains (neighbors i) = true := by
  fin_cases i <;> decide +kernel

theorem active_neighbor_check (i j : Fin 4) :
    dot (activeRoots i) (neighbors j) = if i = j then (-2,4) else bound := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem active_seed_complete :
    (rootList.filter (fun n => dot n seed == bound)).all
      (fun n => (List.ofFn activeRoots).contains n) = true := by decide +kernel

theorem seed_bound_check :
    rootList.all (fun r => (bound.sub (dot r seed)).nonneg) = true := by decide +kernel

theorem seed_norm_check : vertexList.all (fun v => dot v v == (8,0)) = true := by decide +kernel

def onSeedFacet (x : Vect) : Bool := dot (activeRoots 0) x == bound
def onSeedRidge (x : Vect) : Bool := onSeedFacet x && dot (activeRoots 1) x == bound

theorem seed_ridge_count : (vertexList.filter onSeedRidge).toFinset.card = 5 := by
  decide +kernel

def meetsSeedFacet (x : Vect) : Bool :=
  x != activeRoots 0 && (vertexList.filter onSeedFacet).any (fun v => dot x v == bound)

theorem seed_facet_ridge_count : (rootList.filter meetsSeedFacet).toFinset.card = 12 := by
  decide +kernel

end Cell120.Vect
