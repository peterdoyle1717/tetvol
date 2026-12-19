import Tetvol.Cover.Assembly
import Tetvol.Cover.Below12
import Tetvol.Cover.Push
import TetvolExec.Wit

/-! # One entry with a hint, and the chunks of a generated list (spec notes/lean-spec-L7-coverage.md §6a)

`checkEntry` (TetvolExec/Wit.lean) tests the witness a hint names: a gluing of two listed caps, a net of the census or
sporadic list, or circumference above 6. `entryCert_of_check` holds for every hint. `size_of_chunks` assembles the
chunks of one size. -/

namespace Tetvol.Bridge
open Taut Chambers TetvolCore TetvolCore.Cover TetvolCore.Wit Tetvol.Census

/-- a face list passing the net check is a 6-net over ℕ -/
theorem isNet_netOf_of_netCheckE {n : ℕ} {F : List Face} (h : NC.netCheckE n F = true) : IsNet (netOf F) := by
  obtain ⟨M, hMF, h6, -⟩ := netCheckE_sound h
  refine IsNet.push (f := Fin.val) Fin.val_injective (isNet_toT M h6) ?_
  ext x
  simp only [netOf, toT, ← hMF, List.mem_toFinset, List.mem_map, Finset.mem_image]
  rfl

/-- the keys of the listed nets with `n` vertices -/
def listKeys (L : List Entry) (n : ℕ) : List (List Face) :=
  (L.filter fun e => e.V == n).filterMap fun e => key e.V (e.faces.map val3)

/-- the keys of the census and sporadic nets with `n` vertices, hashed -/
def listSet (n : ℕ) : Std.HashSet (List Face) :=
  Std.HashSet.ofList (listKeys census n ++ listKeys (Sporadic.allEntries.map Prod.fst) n)

lemma netIso_of_listKey {L : List Entry} (hL : ∀ e ∈ L, IsNet e.net ∧ e.net.verts.card = e.V) {n : ℕ}
    {F K : List Face} (hk : K ∈ listKeys L n) (hF : key n F = some K) : ∃ e ∈ L, NetIso (netOf F) e.net := by
  obtain ⟨e, he, hk'⟩ := List.mem_filterMap.mp hk
  obtain ⟨he, -⟩ := List.mem_filter.mp he
  obtain ⟨h1, h2⟩ := hL e he
  haveI : Nonempty (Fin e.V) := by
    have := h1.four_le_card
    rw [h2] at this
    exact ⟨⟨0, by omega⟩⟩
  exact ⟨e, he, (netIso_of_key_eq hF hk').trans (netIso_map_val3 e.faces).symm⟩

/-- what a gluing key says -/
lemma glueKey_spec {a b : ℕ} {caps : List (Cap a b)} {n i j T s : ℕ} {K : List Face}
    (h : glueKey caps n i j T s = some K) : a + b ≤ T ∧ T % Nat.gcd a b = 0 ∧ s < Nat.gcd a b ∧
      ∃ X Y F, caps[i]? = some X ∧ caps[j]? = some Y ∧ glueTSN X Y T s = some (n, F) ∧
        NC.netCheckE n F = true ∧ key n F = some K := by
  unfold glueKey at h
  split_ifs at h with h0
  split at h
  · rename_i X Y hX hY
    split at h
    · rename_i W F hg
      split_ifs at h with h1
      obtain ⟨rfl, h2⟩ := h1
      exact ⟨h0.1, h0.2.1, h0.2.2, X, Y, F, hX, hY, hg, h2, h⟩
    · simp at h
  · simp at h

lemma glueKeyAt_spec {a b : ℕ} {caps : List (Cap a b)} {n i j s : ℕ} {K : List Face}
    (h : glueKeyAt caps n i j s = some K) : ∃ T, glueKey caps n i j T s = some K := by
  unfold glueKeyAt at h
  split at h
  · exact ⟨_, h⟩
  · simp at h

/-- **A gluing key is a capped gluing**, for a listed type `D`. -/
lemma cappedGluing_of_glueKeyAt {a b : ℕ} (D : TubeData a b) (hD : (⟨a, b, D⟩ : Σ a b, TubeData a b) ∈ twelve)
    {n i j s : ℕ} {F K : List Face} (hk : glueKeyAt D.caps n i j s = some K) (hF : key n F = some K) :
    CappedGluing (netOf F) := by
  obtain ⟨T, h⟩ := glueKeyAt_spec hk
  obtain ⟨h1, h2, h3, X, Y, F', hX, hY, hg, hc, hK⟩ := glueKey_spec h
  have hi := (List.getElem?_eq_some_iff.mp hX).1
  have hj := (List.getElem?_eq_some_iff.mp hY).1
  exact ⟨⟨a, b, D⟩, hD, i, j, T, s, X, Y, n, F', ⟨hi, hj, h2, h3⟩, h1, hX, hY, hg, isNet_netOf_of_netCheckE hc,
    netIso_of_key_eq hF hK⟩

lemma cappedGluing_of_hintKey {n t i j s : ℕ} {F K : List Face} (hk : hintKey n t i j s = some K)
    (hF : key n F = some K) : CappedGluing (netOf F) := by
  unfold hintKey at hk
  split at hk
  · exact cappedGluing_of_glueKeyAt Tube.D21 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D22 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D30 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D31 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D32 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D40 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D41 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D33 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D42 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D50 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D51 (by simp [twelve]) hk hF
  · exact cappedGluing_of_glueKeyAt Tube.D60 (by simp [twelve]) hk hF
  · simp at hk

/-- **A key of the two lists gives a witness.** -/
theorem witnessed_of_listSet {n : ℕ} {F K : List Face} (hk : (listSet n).contains K = true) (hF : key n F = some K) :
    Witnessed (netOf F) := by
  rw [listSet, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_append] at hk
  rcases hk with hk | hk
  · exact Or.inl (netIso_of_listKey (fun e he => ⟨(census_sound e he).1, (census_sound e he).2.1⟩) hk hF)
  · obtain ⟨e, he, hi⟩ := netIso_of_listKey (L := Sporadic.allEntries.map Prod.fst) (fun e he => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨h1, h2, -⟩ := Sporadic.sporadic_sound p hp
      exact ⟨h1, h2⟩) hk hF
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact Or.inr (Or.inl ⟨p, hp, hi⟩)

/-- **An entry passing the check has its certificate, whatever the hint.** -/
theorem entryCert_of_check {n : ℕ} {h : Hint} {F : List Face} (hck : checkEntry (listSet n) h n F = true) :
    wfE n F = true ∧ EntryCert n F := by
  unfold checkEntry at hck
  rw [Bool.and_eq_true, Bool.and_eq_true] at hck
  obtain ⟨⟨hw, hc⟩, hck⟩ := hck
  refine ⟨hw, hc, fun hcirc => ?_⟩
  split at hck
  · split at hck
    · rename_i K K' hK hK'
      rw [← eq_of_beq hck] at hK'
      exact Or.inr (Or.inr (cappedGluing_of_hintKey hK' hK))
    · simp at hck
  · split at hck
    · rename_i K hK
      exact witnessed_of_listSet hck hK
    · simp at hck
  · rw [hcirc] at hck; simp at hck

lemma checkFrom_spec {S : Std.HashSet (List Face)} {H : Array Hint} {n : ℕ} {L : List (List Face)} :
    ∀ {i : ℕ}, checkFrom S H n i L = true → ∀ F ∈ L, ∃ h, checkEntry S h n F = true := by
  induction L with
  | nil => simp
  | cons G L ih =>
    intro i h F hF
    rw [checkFrom, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hF with rfl | hF
    · exact ⟨_, h.1⟩
    · exact ih h.2 F hF

/-! ## Chunks of a list -/

/-- chunk `k` of `L`, `B` entries; the last chunk is the whole tail -/
def slice (L : List (List Face)) (B k : ℕ) (last : Bool) : List (List Face) :=
  if last then L.drop (k * B) else (L.drop (k * B)).take B

/-- the check of one chunk of the generated list at `n`, with hints `H` -/
def chunkOK (seeds : ℕ → List (List Face)) (H : Array Hint) (n B k : ℕ) (last : Bool) : Bool :=
  checkFrom (listSet n) H n (k * B) (slice (gen seeds n) B k last)

lemma entryCert_of_chunk {seeds : ℕ → List (List Face)} {H : Array Hint} {n B k : ℕ} {last : Bool}
    (h : chunkOK seeds H n B k last = true) : ∀ F ∈ slice (gen seeds n) B k last, wfE n F = true ∧ EntryCert n F := by
  intro F hF
  obtain ⟨h', hh⟩ := checkFrom_spec h F hF
  exact entryCert_of_check hh

lemma mem_slice {L : List (List Face)} {B K : ℕ} (hB : 0 < B) {F : List Face} (hF : F ∈ L) :
    (∃ k < K, F ∈ slice L B k false) ∨ F ∈ slice L B K true := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
  rcases Nat.lt_or_ge i (K * B) with h | h
  · have hdm : i / B * B + i % B = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i B
    refine Or.inl ⟨i / B, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), ?_⟩
    refine List.mem_iff_getElem?.mpr ⟨i % B, ?_⟩
    rw [slice, if_neg (by simp), List.getElem?_take_of_lt (Nat.mod_lt _ hB), List.getElem?_drop, hdm,
      List.getElem?_eq_getElem hi]
  · refine Or.inr (List.mem_iff_getElem?.mpr ⟨i - K * B, ?_⟩)
    rw [slice, if_pos rfl, List.getElem?_drop, Nat.add_sub_cancel' h, List.getElem?_eq_getElem hi]

/-- **The chunks of a size cover its list.** -/
theorem size_of_chunks {seeds : ℕ → List (List Face)} {H : Array Hint} {n B K : ℕ} (hB : 0 < B)
    (h : ∀ k < K, chunkOK seeds H n B k false = true) (hlast : chunkOK seeds H n B K true = true) :
    ∀ F ∈ gen seeds n, wfE n F = true ∧ EntryCert n F := by
  intro F hF
  rcases mem_slice (K := K) hB hF with ⟨k, hk, hm⟩ | hm
  · exact entryCert_of_chunk (h k hk) F hm
  · exact entryCert_of_chunk hlast F hm

end Tetvol.Bridge
