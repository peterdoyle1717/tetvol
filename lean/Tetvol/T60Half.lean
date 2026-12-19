import Tetvol.HalfTurn
import Tetvol.T60Leaf

/-!
# The half turn on chains (spec notes/lean-spec-T60.md §9.6)

`rawG_half` turns a capped tube over when it is a 6-net. Here the same symbolic map, without `IsNet`: the chain of
the turned gluing is a relabelling of the chain of the gluing, by a map injective on its vertices.
-/

namespace Tetvol
open TetvolCore Taut

section
variable {p q : ℕ}

theorem rawG_half_chain (hc : 0 < p + q) {X Y : Cap p q} (hFX : F2 X) (hFY : F2 Y) {w : ℤ × ℤ}
    (hT : 0 < level p q w) {R : List (ℕ × ℕ × ℕ)} (hR : rawG X Y w = some R) :
    ∃ R', rawG Y X w = some R' ∧ ∃ g : ℕ → ℕ, Set.InjOn g (vert (netOf R).chain : Set ℕ) ∧
      relabelOn g (netOf R).chain = (netOf R').chain := by
  classical
  obtain ⟨T, hw⟩ : ∃ T, level p q w = T := ⟨_, rfl⟩
  unfold rawG at hR
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 hR
  obtain ⟨S', hS', hcyc⟩ := symG_half hc X Y hT hS
  refine ⟨S'.map fun t => TetvolCore.rot (map3' (labS p q Y.deg.length X.deg.length) t), by simp [rawG, hS'], ?_⟩
  set n0 := X.deg.length
  set n1 := Y.deg.length
  set D : Set SV := {u | InDom p q n0 n1 T u} with hD
  have hdom := ht_symG_dom hc hFX hFY hw hS
  have hinj : Set.InjOn (labS p q n0 n1) D := labS_injOn hc n0 n1 T
  have hinj' := labS_injOn hc n1 n0 T
  set g : ℕ → ℕ := fun n => labS p q n1 n0 (hv p q w (Function.invFunOn (labS p q n0 n1) D n)) with hgdef
  have hg : ∀ u ∈ D, g (labS p q n0 n1 u) = labS p q n1 n0 (hv p q w u) := fun u hu => by
    simp only [hgdef, hinj.leftInvOn_invFunOn hu]
  have hverts : ∀ a ∈ {a | ∃ u ∈ S.map (map3' (labS p q n0 n1)), a ∈ tri u}, ∃ x ∈ D, a = labS p q n0 n1 x := by
    rintro a ⟨u, hu, ha⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
    obtain ⟨d1, d2, d3⟩ := hdom s hs
    simp only [tri, map3', Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [⟨_, d1, rfl⟩, ⟨_, d2, rfl⟩, ⟨_, d3, rfl⟩]
  have hgi : Set.InjOn g {a | ∃ u ∈ S.map (map3' (labS p q n0 n1)), a ∈ tri u} := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := hverts a ha
    obtain ⟨v, hv', rfl⟩ := hverts b hb
    rw [hg u hu, hg v hv'] at hab
    have e := hinj' (hv_dom hc hw hu) (hv_dom hc hw hv') hab
    have : u = v := by
      calc u = hv p q w (hv p q w u) := (hv_hv hc w hu).symm
        _ = hv p q w (hv p q w v) := by rw [e]
        _ = v := hv_hv hc w hv'
    rw [this]
  refine ⟨g, fun a ha b hb hab => hgi (vert_cF (by rwa [netOf_chain_eq_cF] at ha))
    (vert_cF (by rwa [netOf_chain_eq_cF] at hb)) hab, ?_⟩
  rw [netOf_chain_eq_cF, netOf_chain_eq_cF, relabelOn_cF g hgi, List.map_map]
  have hgs : ∀ s ∈ S, (map3' g ∘ map3' (labS p q n0 n1)) s = map3' (labS p q n1 n0) (map3' (hv p q w) s) := by
    intro s hs
    obtain ⟨d1, d2, d3⟩ := hdom s hs
    simp only [Function.comp, map3', hg _ d1, hg _ d2, hg _ d3]
  rw [List.map_congr_left hgs]
  refine cF_congr_cyc ?_ ?_
  · intro u hu
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
    obtain ⟨s', hs', h'⟩ := (hcyc (map3' (hv p q w) s)).1 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, CycR.refl _⟩
    exact ⟨_, List.mem_map.2 ⟨s', hs', rfl⟩, h'.map _⟩
  · intro v hv'
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hv'
    obtain ⟨_, hm, h'⟩ := (hcyc s').2 ⟨s', hs', CycR.refl _⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
    exact ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, h'.map _⟩

end

/-- the half turn on chains at an admissible length -/
theorem rawTS_half_chain {a b : ℕ} (hc : 0 < a + b) (hu : level a b (unitLevel a b) = (Nat.gcd a b : ℤ))
    {X Y : Cap a b} (hFX : F2 X) (hFY : F2 Y) {T s : ℕ} (hd : Nat.gcd a b ∣ T) (hT : 0 < T)
    {R : List (ℕ × ℕ × ℕ)} (hR : rawTS X Y T s = some R) :
    ∃ R', rawTS Y X T s = some R' ∧ ∃ g : ℕ → ℕ, Set.InjOn g (vert (netOf R).chain : Set ℕ) ∧
      relabelOn g (netOf R).chain = (netOf R').chain :=
  rawG_half_chain hc hFX hFY (by rw [level_wposN hu T hd s]; exact_mod_cast hT) hR

end Tetvol
