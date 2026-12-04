import OMAStatements.S_mo_361313

-- Problem: Non-compact dynamical systems
-- Upstream: formal-conjectures statements/mo-361313.lean:0 (declaration OMA.S_mo_361313.main)
-- Credit: @illya-naumov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`E` is the closure of the maps `a g` in the product topology on `X → X`.

* Right composition `p ↦ p ∘ q` is continuous for every `q`, and left composition `q ↦ a g ∘ q` is
  continuous because `a g` is. Left composition by `a g` maps the range of `a` into itself, hence
  `E` into `E`; then right composition by `q ∈ E` maps the range of `a` into `E`, hence `E` into
  the closed set `E`.
* If `E` is compact, its image under evaluation at `x` is compact, hence closed, and contains the
  orbit of `x`. Conversely `E` is a closed subset of the product of the orbit closures, which is
  compact by Tychonoff.
* With a dense orbit, one orbit closure is the whole space; and in a compact space all orbit
  closures are compact.
-/

theorem OMA.solution : type_of% @OMA.S_mo_361313.main := by
  intro G X _ _ _ a ha hmul
  dsimp only
  have hR : ∀ q : X → X, Continuous (fun p : X → X => p ∘ q) :=
    fun q => continuous_pi fun x => continuous_apply (q x)
  have hL : ∀ g : G, Continuous (fun q : X → X => a g ∘ q) :=
    fun g => continuous_pi fun x => (ha g).comp (continuous_apply x)
  have hA : ∀ g : G, ∀ q ∈ closure (Set.range a), a g ∘ q ∈ closure (Set.range a) := by
    intro g q hq
    have hmaps : Set.MapsTo (fun q : X → X => a g ∘ q) (Set.range a) (Set.range a) := by
      rintro _ ⟨h, rfl⟩
      exact ⟨g * h, hmul g h⟩
    exact map_mem_closure (hL g) hq hmaps
  have h1 : ∀ p ∈ closure (Set.range a), ∀ q ∈ closure (Set.range a),
      p ∘ q ∈ closure (Set.range a) := by
    intro p hp q hq
    have hmaps : Set.MapsTo (fun p : X → X => p ∘ q) (Set.range a) (closure (Set.range a)) := by
      rintro _ ⟨g, rfl⟩
      exact hA g q hq
    have h : p ∘ q ∈ closure (closure (Set.range a)) :=
      map_mem_closure (f := fun p : X → X => p ∘ q) (hR q) hp hmaps
    rw [closure_closure] at h
    exact h
  have h3 : IsCompact (closure (Set.range a)) ↔
      ∀ x, IsCompact (closure (Set.range (fun g => a g x))) := by
    constructor
    · intro hE x
      have hK : IsCompact ((fun p : X → X => p x) '' closure (Set.range a)) :=
        hE.image (continuous_apply x)
      refine IsCompact.of_isClosed_subset hK isClosed_closure ?_
      refine closure_minimal ?_ hK.isClosed
      rintro _ ⟨g, rfl⟩
      exact ⟨a g, subset_closure ⟨g, rfl⟩, rfl⟩
    · intro hO
      have hP : IsCompact (Set.pi Set.univ (fun x => closure (Set.range (fun g => a g x)))) :=
        isCompact_univ_pi hO
      refine IsCompact.of_isClosed_subset hP isClosed_closure ?_
      refine closure_minimal ?_ (isClosed_set_pi fun x _ => isClosed_closure)
      rintro _ ⟨g, rfl⟩ x _
      exact subset_closure ⟨g, rfl⟩
  have h4 : (∃ x, DenseRange (fun g => a g x)) →
      (IsCompact (closure (Set.range a)) ↔ IsCompact (Set.univ : Set X)) := by
    rintro ⟨x₀, hx₀⟩
    constructor
    · intro hE
      have h := h3.mp hE x₀
      rw [hx₀.closure_range] at h
      exact h
    · intro hX
      exact h3.mpr fun x => IsCompact.of_isClosed_subset hX isClosed_closure (Set.subset_univ _)
  exact ⟨h1, fun q _ => hR q, h3, h4⟩
