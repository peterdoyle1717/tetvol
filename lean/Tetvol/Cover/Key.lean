import Tetvol.Cover.Iso
import Tetvol.IsoFacts
import Tetvol.Glue
import TetvolExec.Cover

/-! # Soundness of the checked key and of `dedup` (spec notes/lean-spec-L7-coverage.md §3)

`key V F = some K` gives `NetIso (netOf F) (netOf K)`; an entry discarded by `dedup` has the key of a kept one. -/

namespace Tetvol
open Taut Census TetvolCore.Cover

lemma tri_sort3 (t : ℕ × ℕ × ℕ) : tri (sort3 t) = tri t := by
  obtain ⟨a, b, c⟩ := t
  simp only [sort3, tri]
  split_ifs <;> ext v <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega

/-- the faces of `M` are the images of those of `N` under a map injective on the vertices of `N` -/
lemma netIso_of_σ {V W : Type*} [LinearOrder V] [LinearOrder W] {N : Net V} {M : Net W} (f : V → W)
    (hf : Set.InjOn f N.verts) (hσ : N.σ.image (Finset.image f) = M.σ) : NetIso N M := by
  refine ⟨f, hf, ?_, hσ⟩
  ext w
  simp only [Net.verts, vertsOf, Finset.mem_image, Finset.mem_biUnion, id, ← hσ]
  constructor
  · rintro ⟨v, ⟨s, hs, hv⟩, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem f hv⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hw⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨v, ⟨s, hs, hv⟩, rfl⟩

/-- **Key soundness.** -/
theorem key_sound {V : ℕ} {F K : List (ℕ × ℕ × ℕ)} (h : key V F = some K) : NetIso (netOf F) (netOf K) := by
  simp only [key] at h
  split at h
  rename_i hc
  swap; · exact absurd h (by simp)
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hp, hlt⟩ := hc
  unfold isPermE at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hp
  obtain ⟨⟨-, -⟩, hnd⟩ := hp
  set lab := canonLab V F
  have hinjR : Set.InjOn (fun i => lab[i]!) (Finset.range V : Set ℕ) := by
    intro i hi j hj hij
    have := List.inj_on_of_nodup_map hnd
    exact this (List.mem_range.mpr (by simpa using hi)) (List.mem_range.mpr (by simpa using hj)) hij
  have hsub : (netOf F).verts ⊆ Finset.range V := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := mem_verts_netOf.mp hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hlt t ht
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hvt
    rw [Finset.mem_range]
    rcases hvt with h | h | h <;> rw [h] <;> assumption
  refine netIso_of_σ (fun i => lab[i]!) (hinjR.mono (by exact_mod_cast hsub)) ?_
  ext s
  simp only [Net.σ, netOf, Finset.mem_image, List.mem_toFinset, (List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by rw [relabel, tri_sort3]; simp [tri, Finset.image_insert]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by rw [relabel, tri_sort3]; simp [tri, Finset.image_insert]⟩

/-- equal keys give isomorphic nets -/
theorem netIso_of_key_eq {V W : ℕ} {F G K : List (ℕ × ℕ × ℕ)} (hF : key V F = some K) (hG : key W G = some K) :
    NetIso (netOf F) (netOf G) :=
  (key_sound hF).trans (key_sound hG).symm

/-! ## `dedup` -/

abbrev DAcc := Std.HashMap (List Face) Unit × List (List Face)

def dstep (V : ℕ) (acc : DAcc) (F : List Face) : DAcc :=
  match key V F with
  | none => (acc.1, F :: acc.2)
  | some k => if acc.1.contains k then acc else (acc.1.insert k (), F :: acc.2)

lemma dedup_eq (V : ℕ) (L : List (List Face)) : dedup V L = (L.foldl (dstep V) ({}, [])).2.reverse := rfl

/-- the invariant of the fold -/
def DInv (V : ℕ) (acc : DAcc) : Prop := ∀ k, acc.1.contains k = true → ∃ G ∈ acc.2, key V G = some k

lemma dstep_inv {V : ℕ} {acc : DAcc} (h : DInv V acc) (F : List Face) : DInv V (dstep V acc F) := by
  intro k hk
  unfold dstep at hk ⊢
  split at hk <;> rename_i hkF
  · obtain ⟨G, hG, hGk⟩ := h k hk; exact ⟨G, List.mem_cons_of_mem _ hG, hGk⟩
  · split_ifs at hk ⊢ with hc
    · exact h k hk
    · rw [Std.HashMap.contains_insert] at hk
      rcases Bool.or_eq_true_iff.mp hk with hk | hk
      · exact ⟨F, List.mem_cons_self, by rw [hkF, (beq_iff_eq.mp hk)]⟩
      · obtain ⟨G, hG, hGk⟩ := h k hk; exact ⟨G, List.mem_cons_of_mem _ hG, hGk⟩

lemma dfold {V : ℕ} (L : List (List Face)) : ∀ acc : DAcc, DInv V acc →
    DInv V (L.foldl (dstep V) acc) ∧ (∀ G ∈ acc.2, G ∈ (L.foldl (dstep V) acc).2) ∧
    (∀ F ∈ L, F ∈ (L.foldl (dstep V) acc).2 ∨ ∃ k, key V F = some k ∧
      (L.foldl (dstep V) acc).1.contains k = true) ∧
    (∀ G ∈ (L.foldl (dstep V) acc).2, G ∈ acc.2 ∨ G ∈ L) := by
  induction L with
  | nil => intro acc h; simp [h]
  | cons F L ih =>
    intro acc h
    obtain ⟨i1, i2, i3, i4⟩ := ih (dstep V acc F) (dstep_inv h F)
    simp only [List.foldl_cons]
    -- after the step, `F` is kept or its key is in the map, and the map only grows
    have grow : ∀ k, acc.1.contains k = true → (dstep V acc F).1.contains k = true := by
      intro k hk; unfold dstep; split
      · exact hk
      · split_ifs
        · exact hk
        · rw [Std.HashMap.contains_insert]; simp [hk]
    have keep : ∀ G ∈ acc.2, G ∈ (dstep V acc F).2 := by
      intro G hG; unfold dstep; split
      · exact List.mem_cons_of_mem _ hG
      · split_ifs
        · exact hG
        · exact List.mem_cons_of_mem _ hG
    have back : ∀ G ∈ (dstep V acc F).2, G ∈ acc.2 ∨ G = F := by
      intro G hG; unfold dstep at hG; split at hG
      · rcases List.mem_cons.mp hG with h | h
        · exact Or.inr h
        · exact Or.inl h
      · split_ifs at hG
        · exact Or.inl hG
        · rcases List.mem_cons.mp hG with h | h
          · exact Or.inr h
          · exact Or.inl h
    -- the map of the final accumulator contains every key of an earlier map
    have mono : ∀ (L' : List (List Face)) (a : DAcc) k, a.1.contains k = true →
        (L'.foldl (dstep V) a).1.contains k = true := by
      intro L'; induction L' with
      | nil => intro a k hk; exact hk
      | cons F' L' ih' =>
        intro a k hk; simp only [List.foldl_cons]; apply ih'
        unfold dstep; split
        · exact hk
        · split_ifs
          · exact hk
          · rw [Std.HashMap.contains_insert]; simp [hk]
    refine ⟨i1, fun G hG => i2 G (keep G hG), ?_, ?_⟩
    · intro F' hF'
      rcases List.mem_cons.mp hF' with rfl | hF'
      · have self : F' ∈ (dstep V acc F').2 ∨ ∃ k, key V F' = some k ∧ (dstep V acc F').1.contains k = true := by
          unfold dstep
          cases hk : key V F' with
          | none => exact Or.inl List.mem_cons_self
          | some k =>
            right; refine ⟨k, rfl, ?_⟩
            dsimp only; split_ifs with hc
            · exact hc
            · rw [Std.HashMap.contains_insert]; simp
        rcases self with h | ⟨k, hk, hc⟩
        · exact Or.inl (i2 F' h)
        · exact Or.inr ⟨k, hk, mono L _ k hc⟩
      · exact i3 F' hF'
    · intro G hG
      rcases i4 G hG with h | h
      · rcases back G h with h | rfl
        · exact Or.inl h
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- **`dedup` soundness**: every entry of `L` is isomorphic to a kept one -/
theorem dedup_cover {V : ℕ} {L : List (List Face)} {F : List Face} (hF : F ∈ L) :
    ∃ G ∈ dedup V L, NetIso (netOf F) (netOf G) := by
  have h0 : DInv V (({}, []) : DAcc) := by intro k hk; simp at hk
  obtain ⟨i1, -, i3, -⟩ := dfold (V := V) L _ h0
  rw [dedup_eq]
  rcases i3 F hF with h | ⟨k, hk, hc⟩
  · exact ⟨F, List.mem_reverse.mpr h, ⟨id, Set.injOn_id _, Finset.image_id, by rw [show Finset.image (id : ℕ → ℕ) = id from funext fun s => Finset.image_id, Finset.image_id]⟩⟩
  · obtain ⟨G, hG, hGk⟩ := i1 k hc
    exact ⟨G, List.mem_reverse.mpr hG, netIso_of_key_eq hk hGk⟩

/-- the kept entries are entries of `L` -/
theorem dedup_sub {V : ℕ} {L : List (List Face)} {G : List Face} (hG : G ∈ dedup V L) : G ∈ L := by
  have h0 : DInv V (({}, []) : DAcc) := by intro k hk; simp at hk
  obtain ⟨-, -, -, i4⟩ := dfold (V := V) L _ h0
  rw [dedup_eq, List.mem_reverse] at hG
  rcases i4 G hG with h | h
  · exact (List.not_mem_nil h).elim
  · exact h

end Tetvol
