import Tetvol.T60.CertA
import Tetvol.T60.CertB
import Tetvol.T60.CertC
import Tetvol.T60.CertD
import Tetvol.T60.CertE
import Tetvol.T60.Base
import Tetvol.T60Half
import Tetvol.Tube.T60

/-!
# Theorem T, the terminal family of type (6,0) (spec notes/lean-spec-T60.md §9)

`lower_all`: the lower bound `2 Vof − 10 ≤ Zvol` at every terminal state with `T ≥ 12`, by strong induction on the
vertex count: the bottom cap's certificate when `T ≥ 6(k + 2)` there (`step`), else the top cap's after the half
turn on chains, else a base state (`base_lower`, given the computer check `Base.Checked`, proved by `native_decide`
in Tetvol/T60/BaseChecked.lean). `terminal60`: with `IsNet`, the cone at a vertex
of degree 6 gives the upper bound, so the shortfall is 0, which is `D60.TerminalProp`. `families60'`: the capped
tubes of type (6,0) with the terminal family proved, given the computer checks of the direct and base states.
-/

namespace Tetvol.T60
open Taut Tetvol TetvolCore

lemma hF2 : ∀ X ∈ caps60, F2 X := (Tube.D60.locOK_parts (Tube.D60.locOK_of Tube.cert60)).2.1

lemma cert_for {i : ℕ} (hi : i ∈ terms) : ∃ c : Cert, certOK c = true ∧ c.i = i ∧ c.k = kOf i := by
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  exacts [⟨certA, certA_ok, rfl, rfl⟩, ⟨certB, certB_ok, rfl, rfl⟩, ⟨certC, certC_ok, rfl, rfl⟩,
    ⟨certD, certD_ok, rfl, rfl⟩, ⟨certE, certE_ok, rfl, rfl⟩]

lemma termCap {i : ℕ} (hi : i ∈ terms) : ∃ X, caps60[i]? = some X ∧ 0 ≤ capA6I X := by
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by decide⟩

lemma VofC_ge {i j : ℕ} (hi : i ∈ terms) (hj : j ∈ terms) (T : ℕ) : (T : ℤ) + 2 ≤ VofC i j T := by
  obtain ⟨X, hX, h0⟩ := termCap hi
  obtain ⟨Y, hY, h1⟩ := termCap hj
  simp only [VofC, hX, hY]
  have := Int.ediv_nonneg (add_nonneg h0 h1) (by norm_num : (0 : ℤ) ≤ 6)
  omega

lemma VofC_comm (i j T : ℕ) : VofC i j T = VofC j i T := by
  unfold VofC
  rcases caps60[i]? with _ | X <;> rcases caps60[j]? with _ | Y <;> simp [add_comm]

lemma kOf_le (i : ℕ) : kOf i ≤ 3 := by unfold kOf; split_ifs <;> omega

/-- **The lower bound** at every terminal state, by strong induction on the vertex count. -/
theorem lower_all (hbase : Base.Checked) : ∀ (n : ℕ) (V : ℤ), V < n → LowerV V := by
  intro n
  induction n with
  | zero =>
    intro V hV i j T s hi hj _ _ _ hVof
    have := VofC_ge hi hj T
    omega
  | succ n ih =>
    intro V hV
    by_cases hlt : V < n
    · exact ih V hlt
    have ihV : ∀ V' < V, LowerV V' := fun V' h => ih V' (by omega)
    intro i j T s hi hj hT12 hT6 hs hVof
    obtain ⟨c, hc, hci, hck⟩ := cert_for hi
    by_cases h1 : 6 * (kOf i + 2) ≤ T
    · have := step hF2 c hc hj (by rw [hck]; exact h1) hT6 hs (by rw [hci, hVof]; exact ihV)
      rwa [hci] at this
    obtain ⟨c', hc', hci', hck'⟩ := cert_for hj
    by_cases h2 : 6 * (kOf j + 2) ≤ T
    · -- the half turn, then the top cap's certificate
      intro X Y R hX hY hR hbd
      have hd6 : Nat.gcd 6 0 ∣ T := by simpa using Nat.dvd_of_mod_eq_zero hT6
      obtain ⟨R', hR', g, hg, hrel⟩ := rawTS_half_chain (by norm_num) hu60 (hF2 X (List.mem_of_getElem? hX))
        (hF2 Y (List.mem_of_getElem? hY)) hd6 (by omega) hR
      have hst := step hF2 c' hc' hi (by rw [hck']; exact h2) hT6 hs
        (by rw [hci', VofC_comm, hVof]; exact ihV)
      rw [hci'] at hst
      have hbd' : bdry (netOf R').chain = 0 := by
        rw [← hrel, bdry_relabelOn g (injOn_of_vert hg), hbd, map_zero]
      have := hst Y X R' hY hX hR' hbd'
      rwa [← hrel, Zvol_relabelOn hbd (pure_netOf R) hg, VofC_comm] at this
    · -- a base state
      have hk1 := kOf_le i
      have hT3 : T = 12 ∨ T = 18 ∨ T = 24 := by omega
      have hb := hbase
      simp only [Base.Checked, baseAll, basePair, List.all_eq_true] at hb
      have := hb i hi j hj T (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) s
        (List.mem_range.2 hs)
      have h1' : T < 6 * (kOf i + 2) := by omega
      have h2' : T < 6 * (kOf j + 2) := by omega
      simp only [h1', h2', decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
      exact base_lower this

/-- the cone at a vertex of degree 6 -/
lemma tetvol_le_net {N : Net ℕ} (hN : IsNet N) (hV : 12 < N.verts.card) : tetvol N + 10 ≤ 2 * N.verts.card := by
  obtain ⟨w, -, hw6, -⟩ := hN.exists_deg6_notMem (T := ∅) (S := ∅) (Finset.empty_subset _) (by simpa using hV)
  have hc := Zvol_add_deg_le w hN.closed
  have hd : Taut.deg w N.chain = 6 := by rw [Net.deg_chain hN, hw6]
  have hn := Net.nrm_chain hN
  have h2 := two_mul_card_verts hN.sphere
  have : N.verts = vertsOf N.σ := rfl
  rw [this] at hV ⊢
  rw [tetvol]
  omega

lemma term_mem : ∀ i, Tube.D60.term i = true → i ∈ terms := by
  have h : (List.range Tube.D60.mv.length).all (fun i => !Tube.D60.term i || terms.contains i) = true := by decide
  intro i hi
  have hlt : i < Tube.D60.mv.length := by
    by_contra hge
    simp [TubeData.term, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
  have := List.all_eq_true.1 h i (List.mem_range.2 hlt)
  simp only [hi, Bool.not_true, Bool.false_or, List.contains_iff_mem] at this
  exact this

/-- **Theorem T.** The terminal family of type (6,0): shortfall 0. -/
theorem terminal60 (hbase : Base.Checked) : Tube.D60.TerminalProp := by
  intro i j T s X Y R v hA hf hX hY hR hN hV
  have hT6 : T % 6 = 0 := by simpa [TubeData.d] using hA.hT
  have hs : s < 6 := by simpa [TubeData.d] using hA.hs
  have hfam : Tube.D60.fam = some ⟨12, 0, 0⟩ := rfl
  simp only [TubeData.famAt, hfam, Bool.and_eq_true, decide_eq_true_eq] at hf
  split_ifs at hf with hc
  obtain ⟨⟨hti, htj⟩, hT12⟩ := hc
  simp only [Fam.val] at hf
  split_ifs at hf
  obtain rfl := (Option.some.inj hf).symm
  have hi := term_mem i hti
  have hj := term_mem j htj
  have hcaps : Tube.D60.caps = caps60 := rfl
  have hX' : caps60[i]? = some X := by rw [← hcaps]; exact hX
  have hY' : caps60[j]? = some Y := by rw [← hcaps]; exact hY
  have hVC : ((netOf R).verts.card : ℤ) = VofC i j T := by
    rw [hV]; simp only [TubeData.Vof, VofC, hcaps, hX', hY']
  have hlow := lower_all hbase ((VofC i j T).toNat + 1) (VofC i j T) (by omega) i j T s hi hj hT12 hT6 hs rfl
    X Y R hX' hY' hR hN.closed
  have hge := VofC_ge hi hj T
  have hup := tetvol_le_net hN (by omega)
  have ht : (tetvol (netOf R) : ℤ) = Zvol (netOf R).chain := rfl
  rw [shortfall]
  push_cast
  simp
  omega

/-- **The capped tubes of type (6,0)**, with the terminal family proved: given the computer check of the direct
states and of the base states of Theorem T, every capped tube of the type at an admissible state, when it is a 6-net,
has shortfall `Gcert`. -/
theorem families60' (hdir : Direct.Checked60) (hbase : Base.Checked) :
    ∀ V i j T s (X Y : Cap 6 0) F, Tube.D60.Adm i j T s → Tube.D60.c ≤ T → Tube.D60.caps[i]? = some X →
      Tube.D60.caps[j]? = some Y → glueTSN X Y T s = some (V, F) → IsNet (netOf F) →
      Tube.D60.Gcert i j T s = some (shortfall (netOf F)) :=
  Tube.families60 hdir (terminal60 hbase)

end Tetvol.T60
