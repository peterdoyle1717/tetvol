import TetvolCore.Direct
import Tetvol.EvalMemo
import Tetvol.RelabelOn
import Tetvol.IsoFacts
import Tetvol.Glue
import Tetvol.IsNetMap

/-! # The direct states: from the glued net over ℕ to the checked net over `Fin V` (spec
notes/lean-spec-L3-M5-direct.md) -/

namespace Tetvol
open Taut TetvolCore

/-- the net over `Fin e.V` of a state's gluing -/
def dnet {a b : ℕ} (caps : List (Cap a b)) (e : DState) : Net (Fin e.V) := ⟨(finL e.V (dfaces caps e)).toFinset⟩

/-- a face over `Fin n`, read over ℕ -/
def val3 {n : ℕ} (x : Tri n) : ℕ × ℕ × ℕ := (x.1.val, x.2.1.val, x.2.2.val)

lemma map_finL {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (h : allLt n F = true) : (finL n F).map val3 = F := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    simp only [allLt, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hF⟩ := h
    have ht : t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n := ⟨h1, h2, h3⟩
    have hc : finL n (t :: F) = (⟨t.1, h1⟩, ⟨t.2.1, h2⟩, ⟨t.2.2, h3⟩) :: finL n F := by simp [finL, ht]
    rw [hc, List.map_cons, ih hF]; rfl

lemma tri_val3 {n : ℕ} (x : Tri n) : tri (val3 x) = (tri x).image Fin.val := by
  simp [tri, val3, Finset.image_insert, Finset.image_singleton]

lemma netOf_faces {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (h : allLt n F = true) :
    (netOf F).faces = (finL n F).toFinset.image val3 := by
  conv_lhs => rw [← map_finL h]
  ext x; simp [netOf]

lemma netOf_σ {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (h : allLt n F = true) :
    (⟨(finL n F).toFinset⟩ : Net (Fin n)).σ.image (Finset.image Fin.val) = (netOf F).σ := by
  simp only [Net.σ, netOf_faces h, Finset.image_image]
  exact Finset.image_congr fun x _ => (tri_val3 x).symm

lemma netOf_verts {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (h : allLt n F = true) :
    (⟨(finL n F).toFinset⟩ : Net (Fin n)).verts.image Fin.val = (netOf F).verts := by
  rw [Net.verts, Net.verts, ← netOf_σ h, vertsOf, vertsOf, Finset.image_biUnion, Finset.biUnion_image]
  rfl

/-- the glued net over ℕ and the checked net over `Fin n` are isomorphic -/
lemma netIso_finL {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (h : allLt n F = true) :
    Census.NetIso (⟨(finL n F).toFinset⟩ : Net (Fin n)) (netOf F) :=
  ⟨Fin.val, Fin.val_injective.injOn, netOf_verts h, netOf_σ h⟩

/-- `glueTS` at a position in `ZMod d` is `glueTSN` at its canonical lift -/
lemma glueTS_eq_glueTSN {a b : ℕ} (X Y : Cap a b) (T : ℕ) (s : ZMod (Nat.gcd a b)) :
    glueTS X Y T s = glueTSN X Y T s.val := rfl

/-- the gluing of a state is that of its caps -/
lemma glueAt_eq {a b : ℕ} {caps : List (Cap a b)} {e : DState} {X Y : Cap a b} (hX : caps[e.i]? = some X)
    (hY : caps[e.j]? = some Y) : glueAt caps e = glueTSN X Y e.T e.s := by
  simp [glueAt, hX, hY]

/-- **The bridge.** A state passing the check has, at its gluing (when that is a 6-net), `e.V` vertices and shortfall
`2 e.V − 10 − e.t`. `IsNet` of the net over `Fin e.V` is pulled back from the hypothesis (`IsNet.pull`), and its
vertex count is `glue_verts`'s. -/
theorem direct_bridge {a b : ℕ} {caps : List (Cap a b)} {refs : List RefData} {e : DState}
    (hok : dOK caps refs e = true) (hcaps : capsOK caps = true) {X Y : Cap a b} (hX : caps[e.i]? = some X)
    (hY : caps[e.j]? = some Y) {V : ℕ} {F : List (ℕ × ℕ × ℕ)} (hg : glueTSN X Y e.T e.s = some (V, F))
    (hM : IsNet (netOf F)) : V = e.V ∧ shortfall (netOf F) = 2 * (e.V : ℤ) - 10 - e.t := by
  have hga : glueAt caps e = some (V, F) := by rw [glueAt_eq hX hY, hg]
  simp only [dOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hga, Option.map_some] at hok
  obtain ⟨⟨⟨⟨⟨hs, -⟩, hV⟩, hlt⟩, hnd⟩, htv⟩ := hok
  have hV : V = e.V := Option.some.inj hV
  have hF : dfaces caps e = F := by simp [dfaces, hga]
  rw [hF] at hlt hnd htv
  refine ⟨hV, ?_⟩
  have hN : IsNet (⟨(finL e.V F).toFinset⟩ : Net (Fin e.V)) :=
    IsNet.pull Fin.val_injective hM (by rw [netOf_faces hlt]; rfl)
  have hc0 : 0 < a + b := by
    rcases Nat.eq_zero_or_pos (a + b) with h | h
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb; simp at hs
    · exact h
  have hXl := List.mem_of_getElem? hX
  have hYl := List.mem_of_getElem? hY
  have hverts := (glue_verts hc0 X Y _ (capsOK_mem hcaps hXl).1 (capsOK_mem hcaps hYl).1 (capsOK_mem hcaps hXl).2
    hg).1
  have hc : (⟨(finL e.V F).toFinset⟩ : Net (Fin e.V)).verts.card = e.V := by
    rw [← (netIso_finL hlt).card_verts, hverts, Finset.card_range, hV]
  rw [← Census.NetIso.shortfall_eq hN hM (netIso_finL hlt), shortfall, hc, tetvol_of_tvM hnd hN htv]

/-- the decided condition on a state (all of it executable: `dOK`) -/
def DirectChecked {a b : ℕ} (caps : List (Cap a b)) (refs : List RefData) (e : DState) : Prop :=
  dOK caps refs e = true

instance {a b : ℕ} (caps : List (Cap a b)) (refs : List RefData) (e : DState) :
    Decidable (DirectChecked caps refs e) := inferInstanceAs (Decidable (_ = _))

/-- a checked state's position and length are admissible: `s < d` and `d ∣ T` -/
lemma DirectChecked.adm {a b : ℕ} {caps : List (Cap a b)} {refs : List RefData} {e : DState}
    (h : DirectChecked caps refs e) : e.s < Nat.gcd a b ∧ Nat.gcd a b ∣ e.T := by
  have := h
  simp only [DirectChecked, dOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1.1.1.1, Nat.dvd_of_mod_eq_zero this.1.1.1.1.2⟩

/-- the soundness of a list of checked states -/
theorem direct_sound_of {a b : ℕ} {caps : List (Cap a b)} {refs : List RefData} {l : List DState}
    (hcaps : capsOK caps = true) (h : ∀ e ∈ l, DirectChecked caps refs e) :
    ∀ e ∈ l, ∀ (X Y : Cap a b) (V : ℕ) (F : List (ℕ × ℕ × ℕ)),
      caps[e.i]? = some X → caps[e.j]? = some Y → glueTSN X Y e.T e.s = some (V, F) → IsNet (netOf F) →
      V = e.V ∧ shortfall (netOf F) = 2 * (e.V : ℤ) - 10 - e.t := by
  intro e he X Y V F hX hY hg hM
  exact direct_bridge (h e he) hcaps hX hY hg hM

end Tetvol
