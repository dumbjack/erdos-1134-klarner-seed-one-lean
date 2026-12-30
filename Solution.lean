/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 洪浩淼 (Hong Haomiao).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

open Filter

open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
public noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
@[expose]
public noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos1134

/-- The smallest set containing $s$ and closed under $x \mapsto 2x$, $x \mapsto 3x+2$,
and $x \mapsto 6x+3$. -/
@[expose]
public def klarnerOrbit (s : ℕ) : Set ℕ :=
  ⋂₀ {S : Set ℕ | s ∈ S ∧ ∀ x ∈ S, 2 * x ∈ S ∧ 3 * x + 2 ∈ S ∧ 6 * x + 3 ∈ S}

namespace KlarnerProof

/-! ### 1. Affine Word Algebra -/

private inductive Gen
  | R  -- x ↦ 2x
  | S  -- x ↦ 3x + 2
  | T  -- x ↦ 6x + 3
  deriving DecidableEq

private abbrev Word := List Gen

private def evalGenNat : Gen → ℕ → ℕ
  | .R, x => 2 * x
  | .S, x => 3 * x + 2
  | .T, x => 6 * x + 3

private def evalGenQ : Gen → ℚ → ℚ
  | .R, x => 2 * x
  | .S, x => 3 * x + 2
  | .T, x => 6 * x + 3

private def evalWordNat : Word → ℕ → ℕ
  | [], x => x
  | g :: w, x => evalGenNat g (evalWordNat w x)

private def evalWordQ : Word → ℚ → ℚ
  | [], x => x
  | g :: w, x => evalGenQ g (evalWordQ w x)

private def slope : Word → ℕ
  | [] => 1
  | .R :: w => 2 * slope w
  | .S :: w => 3 * slope w
  | .T :: w => 6 * slope w

private def shift : Word → ℕ
  | [] => 0
  | .R :: w => 2 * shift w
  | .S :: w => 3 * shift w + 2
  | .T :: w => 6 * shift w + 3

private def n2 : Word → ℕ
  | [] => 0
  | .R :: w => n2 w + 1
  | .S :: w => n2 w
  | .T :: w => n2 w + 1

private def m3 : Word → ℕ
  | [] => 0
  | .R :: w => m3 w
  | .S :: w => m3 w + 1
  | .T :: w => m3 w + 1

private lemma slope_eq (w : Word) : slope w = 2 ^ n2 w * 3 ^ m3 w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    cases g <;> simp [slope, n2, m3, ih, pow_succ] <;> ring

private lemma slope_pos (w : Word) : 0 < slope w := by
  rw [slope_eq]; positivity

private lemma evalWordNat_eq (w : Word) (x : ℕ) :
    evalWordNat w x = slope w * x + shift w := by
  induction w with
  | nil => simp [evalWordNat, slope, shift]
  | cons g w ih =>
    cases g <;> simp [evalWordNat, evalGenNat, slope, shift, ih] <;> ring

private lemma evalWordQ_eq (w : Word) (x : ℚ) :
    evalWordQ w x = (slope w : ℚ) * x + (shift w : ℚ) := by
  induction w with
  | nil => simp [evalWordQ, slope, shift]
  | cons g w ih =>
    cases g <;> simp [evalWordQ, evalGenQ, slope, shift, ih] <;> ring

private lemma evalWordQ_append (u v : Word) (x : ℚ) :
    evalWordQ (u ++ v) x = evalWordQ u (evalWordQ v x) := by
  induction u with
  | nil => rfl
  | cons g u ih => simp [evalWordQ, ih]

private lemma n2_append (u v : Word) : n2 (u ++ v) = n2 u + n2 v := by
  induction u with
  | nil => simp [n2]
  | cons g u ih => cases g <;> simp [n2, ih] <;> omega

private lemma m3_append (u v : Word) : m3 (u ++ v) = m3 u + m3 v := by
  induction u with
  | nil => simp [m3]
  | cons g u ih => cases g <;> simp [m3, ih] <;> omega

private lemma n2_replicate_R (k : ℕ) : n2 (List.replicate k .R) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, n2, ih]

private lemma m3_replicate_R (k : ℕ) : m3 (List.replicate k .R) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, m3, ih]

private lemma shift_replicate_R (k : ℕ) (w : Word) :
    shift (List.replicate k .R ++ w) = 2 ^ k * shift w := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, shift, ih, pow_succ]; ring

private lemma n2_pos_of_getLast_R {w : Word} (h : w.getLast? = some .R) : 0 < n2 w := by
  induction w with
  | nil => simp at h
  | cons g w ih =>
    cases w with
    | nil =>
      simp at h
      subst h
      simp [n2]
    | cons g' w' =>
      have h' : (g' :: w').getLast? = some .R := by simpa using h
      have ih' := ih h'
      cases g <;> simp [n2, ih']

/-! ### 2. Rational Orbits and Nice Words (Kalmynin Lemma 6 + Section 4) -/

private def stripR : Word → Word
  | .R :: w => stripR w
  | w => w

private lemma stripR_head_ne_R (w : Word) : (stripR w).head? ≠ some .R := by
  induction w with
  | nil => simp [stripR]
  | cons g w ih => cases g <;> simp [stripR, ih]

private lemma stripR_m3 (w : Word) : m3 (stripR w) = m3 w := by
  induction w with
  | nil => rfl
  | cons g w ih => cases g <;> simp [stripR, m3, ih]

private lemma evalWordQ_stripR (w : Word) (x : ℚ) (h : evalWordQ w x = 0) :
    evalWordQ (stripR w) x = 0 := by
  induction w with
  | nil => exact h
  | cons g w ih =>
    cases g with
    | R =>
      simp [evalWordQ, evalGenQ] at h
      exact ih h
    | S => exact h
    | T => exact h

private lemma stripR_replicate_R (k : ℕ) (w : Word) (hw : w.head? ≠ some .R) :
    stripR (List.replicate k .R ++ w) = w := by
  induction k with
  | zero =>
    cases w with
    | nil => rfl
    | cons g w =>
      cases g
      · simp at hw
      · rfl
      · rfl
  | succ k ih =>
    simp [List.replicate_succ, stripR, ih]

private lemma exists_word_zero (m : ℕ) (hm : 1 ≤ m) :
    ∀ h : ℕ, 0 < h → h < 3 ^ m → ¬ 3 ∣ h →
      ∃ w : Word, evalWordQ w (-(h : ℚ) / (3 : ℚ) ^ m) = 0 ∧ m3 w = m := by
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro h hh hlt hndvd
    by_cases hm1 : m = 1
    · subst hm1
      have h12 : h = 1 ∨ h = 2 := by omega
      rcases h12 with rfl | rfl
      · refine ⟨[.S, .R], ?_, rfl⟩
        simp [evalWordQ, evalGenQ]; ring
      · refine ⟨[.S], ?_, rfl⟩
        simp [evalWordQ, evalGenQ]; ring
    · have hm2 : 2 ≤ m := by omega
      -- Inner strong induction on d = 3^m - h
      suffices hinner : ∀ d : ℕ, ∀ h : ℕ, 3 ^ m - h = d → 0 < h → h < 3 ^ m → ¬ 3 ∣ h →
          ∃ w : Word, evalWordQ w (-(h : ℚ) / (3 : ℚ) ^ m) = 0 ∧ m3 w = m by
        exact hinner (3 ^ m - h) h rfl hh hlt hndvd
      intro d
      induction d using Nat.strongRecOn with
      | ind d ihd =>
        intro h hd hh hlt hndvd
        have h3m_odd : 3 ^ m % 2 = 1 := by
          have : Odd (3 ^ m) := Odd.pow (by decide : Odd 3)
          exact Nat.odd_iff.mp this
        by_cases h1 : 2 * h < 3 ^ m
        · -- Apply R: x ↦ 2x
          have hh' : 0 < 2 * h := by omega
          have hndvd' : ¬ 3 ∣ 2 * h := by
            intro h3
            have := (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3
            rcases this with h32 | h3h
            · omega
            · exact hndvd h3h
          have hd' : 3 ^ m - 2 * h < d := by omega
          obtain ⟨w', hw', hm3'⟩ := ihd (3 ^ m - 2 * h) hd' (2 * h) rfl hh' h1 hndvd'
          refine ⟨w' ++ [.R], ?_, ?_⟩
          · rw [evalWordQ_append]
            have heq : evalWordQ [.R] (-(h : ℚ) / (3 : ℚ) ^ m) =
                -((2 * h : ℕ) : ℚ) / (3 : ℚ) ^ m := by
              simp [evalWordQ, evalGenQ]; ring
            rw [heq]; exact hw'
          · simp [m3_append, m3, hm3']
        · have h1' : 3 ^ m < 2 * h := by omega
          have h3m_eq : 3 ^ m = 3 * 3 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            ring
          by_cases h2 : 3 * h < 2 * 3 ^ m
          · -- Apply T: x ↦ 6x + 3
            set h' := 2 * h - 3 ^ m
            have hh' : 0 < h' := by omega
            have hlt' : h' < 3 ^ (m - 1) := by omega
            have hndvd' : ¬ 3 ∣ h' := by
              intro h3
              have h3pow : 3 ∣ 3 ^ m := by rw [h3m_eq]; exact dvd_mul_right 3 _
              have h32h : 3 ∣ 2 * h := by
                have : 2 * h = h' + 3 ^ m := by omega
                rw [this]; exact dvd_add h3 h3pow
              rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h32h with h32 | h3h
              · omega
              · exact hndvd h3h
            obtain ⟨w', hw', hm3'⟩ := ihm (m - 1) (by omega) (by omega) h' hh' hlt' hndvd'
            refine ⟨w' ++ [.T], ?_, ?_⟩
            · rw [evalWordQ_append]
              have heq : evalWordQ [.T] (-(h : ℚ) / (3 : ℚ) ^ m) =
                  -(h' : ℚ) / (3 : ℚ) ^ (m - 1) := by
                simp only [evalWordQ, evalGenQ]
                have hcast : (h' : ℚ) = 2 * (h : ℚ) - (3 : ℚ) ^ m := by
                  have : (h' : ℚ) + (3 : ℚ) ^ m = 2 * (h : ℚ) := by
                    exact_mod_cast (show h' + 3 ^ m = 2 * h by omega)
                  linarith
                have hpow : (3 : ℚ) ^ m = 3 * (3 : ℚ) ^ (m - 1) := by
                  exact_mod_cast h3m_eq
                have hne : (3 : ℚ) ^ (m - 1) ≠ 0 := by positivity
                rw [hcast, hpow]
                field_simp
                ring
              rw [heq]; exact hw'
            · simp [m3_append, m3, hm3']; omega
          · -- Apply S: x ↦ 3x + 2
            have h2' : 2 * 3 ^ (m - 1) < h := by
              have hne : 3 * h ≠ 2 * 3 ^ m := by
                intro heq
                have : h = 2 * 3 ^ (m - 1) := by omega
                apply hndvd
                rw [this]
                have : 3 ∣ 3 ^ (m - 1) := dvd_pow_self 3 (by omega)
                exact dvd_mul_of_dvd_right this 2
              omega
            set h' := h - 2 * 3 ^ (m - 1)
            have hh' : 0 < h' := by omega
            have hlt' : h' < 3 ^ (m - 1) := by omega
            have hndvd' : ¬ 3 ∣ h' := by
              intro h3
              have h3pow : 3 ∣ 2 * 3 ^ (m - 1) :=
                dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 2
              have : h = h' + 2 * 3 ^ (m - 1) := by omega
              exact hndvd (this ▸ dvd_add h3 h3pow)
            obtain ⟨w', hw', hm3'⟩ := ihm (m - 1) (by omega) (by omega) h' hh' hlt' hndvd'
            refine ⟨w' ++ [.S], ?_, ?_⟩
            · rw [evalWordQ_append]
              have heq : evalWordQ [.S] (-(h : ℚ) / (3 : ℚ) ^ m) =
                  -(h' : ℚ) / (3 : ℚ) ^ (m - 1) := by
                simp only [evalWordQ, evalGenQ]
                have hcast : (h' : ℚ) = (h : ℚ) - 2 * (3 : ℚ) ^ (m - 1) := by
                  have : (h' : ℚ) + 2 * (3 : ℚ) ^ (m - 1) = (h : ℚ) := by
                    exact_mod_cast (show h' + 2 * 3 ^ (m - 1) = h by omega)
                  linarith
                have hpow : (3 : ℚ) ^ m = 3 * (3 : ℚ) ^ (m - 1) := by
                  exact_mod_cast h3m_eq
                have hne : (3 : ℚ) ^ (m - 1) ≠ 0 := by positivity
                rw [hcast, hpow]
                field_simp
                ring
              rw [heq]; exact hw'
            · simp [m3_append, m3, hm3']; omega

private lemma exists_nice_reduced (m h : ℕ) (hm : 1 ≤ m) (hh : 0 < h)
    (h2lt : 2 * h < 3 ^ m) (hndvd : ¬ 3 ∣ h) :
    ∃ u : Word,
      u.head? ≠ some .R ∧
      u.getLast? = some .R ∧
      m3 u = m ∧
      evalWordQ u (-(h : ℚ) / (3 : ℚ) ^ m) = 0 ∧
      2 ^ n2 u ∣ shift u := by
  have hndvd2 : ¬ 3 ∣ 2 * h := by
    intro h3
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3 with h32 | h3h
    · omega
    · exact hndvd h3h
  obtain ⟨w, hw, hm3⟩ := exists_word_zero m hm (2 * h) (by omega) h2lt hndvd2
  set v := stripR w
  have hv_eval : evalWordQ v (-((2 * h : ℕ) : ℚ) / (3 : ℚ) ^ m) = 0 :=
    evalWordQ_stripR w _ hw
  have hv_ne : v ≠ [] := by
    intro hnil
    rw [hnil, evalWordQ] at hv_eval
    have hpos : (0 : ℚ) < ((2 * h : ℕ) : ℚ) / (3 : ℚ) ^ m := by positivity
    rw [neg_div] at hv_eval
    linarith
  have hv_head : v.head? ≠ some .R := stripR_head_ne_R w
  refine ⟨v ++ [.R], ?_, ?_, ?_, ?_, ?_⟩
  · cases hv : v with
    | nil => exact absurd hv hv_ne
    | cons g v' => simpa [hv] using hv_head
  · simp
  · simp [m3_append, m3, v, stripR_m3, hm3]
  · rw [evalWordQ_append]
    have heq : evalWordQ [.R] (-(h : ℚ) / (3 : ℚ) ^ m) =
        -((2 * h : ℕ) : ℚ) / (3 : ℚ) ^ m := by
      simp [evalWordQ, evalGenQ]; ring
    rw [heq]; exact hv_eval
  · have hu_eval : evalWordQ (v ++ [.R]) (-(h : ℚ) / (3 : ℚ) ^ m) = 0 := by
      rw [evalWordQ_append]
      have heq : evalWordQ [.R] (-(h : ℚ) / (3 : ℚ) ^ m) =
          -((2 * h : ℕ) : ℚ) / (3 : ℚ) ^ m := by
        simp [evalWordQ, evalGenQ]; ring
      rw [heq]; exact hv_eval
    rw [evalWordQ_eq, slope_eq] at hu_eval
    have hm3u : m3 (v ++ [.R]) = m := by simp [m3_append, m3, v, stripR_m3, hm3]
    rw [hm3u] at hu_eval
    have h3ne : (3 : ℚ) ^ m ≠ 0 := by positivity
    have hshiftQ : (shift (v ++ [.R]) : ℚ) = ((2 ^ n2 (v ++ [.R]) * h : ℕ) : ℚ) := by
      push_cast at hu_eval ⊢
      have h1 : (2 : ℚ) ^ n2 (v ++ [.R]) * (3 : ℚ) ^ m * (-(h : ℚ) / (3 : ℚ) ^ m) =
          -((2 : ℚ) ^ n2 (v ++ [.R]) * (h : ℚ)) := by
        field_simp
      linarith
    have hshiftNat : shift (v ++ [.R]) = 2 ^ n2 (v ++ [.R]) * h := by
      exact_mod_cast hshiftQ
    exact ⟨h, hshiftNat⟩

private def Hset (m : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (3 ^ m / 2 + 1)).filter (fun h => ¬ 3 ∣ h)

private lemma mem_Hset {m h : ℕ} (_hm : 1 ≤ m) :
    h ∈ Hset m ↔ 0 < h ∧ 2 * h < 3 ^ m ∧ ¬ 3 ∣ h := by
  have hodd : 3 ^ m % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  simp only [Hset, Finset.mem_filter, Finset.mem_Ioo]
  omega

private lemma card_Hset_ge (m : ℕ) (hm : 3 ≤ m) :
    (3 ^ m : ℝ) / 4 ≤ ((Hset m).card : ℝ) := by
  have hsub : (Finset.range ((3 ^ (m - 1) - 1) / 2)).image (fun k => 3 * k + 1) ∪
      (Finset.range ((3 ^ (m - 1) - 1) / 2)).image (fun k => 3 * k + 2) ⊆ Hset m := by
    have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    intro x hx
    rw [mem_Hset (by omega)]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega
  have hdisj : Disjoint
      ((Finset.range ((3 ^ (m - 1) - 1) / 2)).image (fun k => 3 * k + 1))
      ((Finset.range ((3 ^ (m - 1) - 1) / 2)).image (fun k => 3 * k + 2)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
    rcases hx1 with ⟨k1, _, rfl⟩
    rcases hx2 with ⟨k2, _, h⟩
    omega
  have hcard_union :
      (((Finset.range ((3 ^ (m - 1) - 1) / 2)).image (fun k => 3 * k + 1) ∪
        (Finset.range ((3 ^ (m - 1) - 1) / 2)).image (fun k => 3 * k + 2)).card) =
      2 * ((3 ^ (m - 1) - 1) / 2) := by
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => by omega),
        Finset.card_image_of_injective _ (fun a b h => by omega),
        Finset.card_range]
    ring
  have hle : 2 * ((3 ^ (m - 1) - 1) / 2) ≤ (Hset m).card := by
    rw [← hcard_union]
    exact Finset.card_le_card hsub
  have h3m_ge : 9 ≤ 3 ^ (m - 1) := by
    have : 2 ≤ m - 1 := by omega
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by omega) this
  have h3m_eq : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  have h3odd : 3 ^ (m - 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  have hnat : 3 ^ m ≤ 4 * (Hset m).card := by omega
  have hreal : (3 ^ m : ℝ) ≤ 4 * ((Hset m).card : ℝ) := by exact_mod_cast hnat
  linarith

private lemma exists_large_nice_set (M : ℕ) :
    ∃ (n : ℕ) (W : Finset Word),
      (∀ w ∈ W, n2 w = n ∧ w.getLast? = some .R ∧ 2 ^ n ∣ shift w) ∧
      (M : ℝ) / 4 ≤ ∑ w ∈ W, (1 : ℝ) / (3 ^ m3 w : ℝ) := by
  -- Collect pairs (m, h) for m ∈ [3, 3 + M), h ∈ Hset m
  let P : Finset (ℕ × ℕ) :=
    (Finset.Ico 3 (3 + M)).sigma (fun m => Hset m) |>.map
      ⟨fun x => (x.1, x.2), fun a b h => by cases a; cases b; cases h; rfl⟩
  -- For each p ∈ P, choose its reduced nice word u(p)
  have hu_ex : ∀ p : ℕ × ℕ, ∃ u : Word,
      p ∈ P →
        u.head? ≠ some .R ∧
        u.getLast? = some .R ∧
        m3 u = p.1 ∧
        evalWordQ u (-(p.2 : ℚ) / (3 : ℚ) ^ p.1) = 0 ∧
        2 ^ n2 u ∣ shift u := by
    intro ⟨m, h⟩
    by_cases hp : (m, h) ∈ P
    · simp only [P, Finset.mem_map, Finset.mem_sigma, Finset.mem_Ico, Sigma.exists] at hp
      rcases hp with ⟨m', h', ⟨hm', hh'⟩, heq⟩
      cases heq
      rw [mem_Hset (by omega)] at hh'
      obtain ⟨u, h1, h2, h3, h4, h5⟩ := exists_nice_reduced m' h' (by omega) hh'.1 hh'.2.1 hh'.2.2
      exact ⟨u, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨[], fun h' => absurd h' hp⟩
  choose u hu using hu_ex
  let n : ℕ := P.sup (fun p => n2 (u p))
  let lift : ℕ × ℕ → Word := fun p => List.replicate (n - n2 (u p)) .R ++ u p
  have hlift_inj : Set.InjOn lift (P : Set (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := hu p1 hp1
    have h2 := hu p2 hp2
    have hstrip : u p1 = u p2 := by
      have := congrArg stripR heq
      rwa [stripR_replicate_R _ _ h1.1, stripR_replicate_R _ _ h2.1] at this
    have hev1 := h1.2.2.2.1
    have hev2 := h2.2.2.2.1
    rw [hstrip] at hev1
    rw [evalWordQ_eq] at hev1 hev2
    have hsl : (slope (u p2) : ℚ) ≠ 0 := by exact_mod_cast (slope_pos (u p2)).ne'
    have hqeq : -(p1.2 : ℚ) / (3 : ℚ) ^ p1.1 = -(p2.2 : ℚ) / (3 : ℚ) ^ p2.1 := by
      apply mul_left_cancel₀ hsl
      linarith
    have hpos_eq : (p1.2 : ℚ) / (3 : ℚ) ^ p1.1 = (p2.2 : ℚ) / (3 : ℚ) ^ p2.1 := by
      rw [neg_div, neg_div] at hqeq; linarith
    -- Recover p1 = p2 from ¬ 3 ∣ p1.2 and ¬ 3 ∣ p2.2
    have hp1' : 3 ≤ p1.1 ∧ p1.2 ∈ Hset p1.1 := by
      have hp1m : p1 ∈ P := hp1
      simp only [P, Finset.mem_map, Finset.mem_sigma, Finset.mem_Ico, Sigma.exists] at hp1m
      rcases hp1m with ⟨m', h', ⟨hm', hh'⟩, heq'⟩
      have hmeq : m' = p1.1 := congrArg Prod.fst heq'
      have hheq : h' = p1.2 := congrArg Prod.snd heq'
      exact ⟨by omega, hmeq ▸ hheq ▸ hh'⟩
    have hp2' : 3 ≤ p2.1 ∧ p2.2 ∈ Hset p2.1 := by
      have hp2m : p2 ∈ P := hp2
      simp only [P, Finset.mem_map, Finset.mem_sigma, Finset.mem_Ico, Sigma.exists] at hp2m
      rcases hp2m with ⟨m', h', ⟨hm', hh'⟩, heq'⟩
      have hmeq : m' = p2.1 := congrArg Prod.fst heq'
      have hheq : h' = p2.2 := congrArg Prod.snd heq'
      exact ⟨by omega, hmeq ▸ hheq ▸ hh'⟩
    have hnd1 : ¬ 3 ∣ p1.2 := ((mem_Hset (by omega)).mp hp1'.2).2.2
    have hnd2 : ¬ 3 ∣ p2.2 := ((mem_Hset (by omega)).mp hp2'.2).2.2
    have hcrossQ : (p1.2 : ℚ) * (3 : ℚ) ^ p2.1 = (p2.2 : ℚ) * (3 : ℚ) ^ p1.1 := by
      have h3a : (3 : ℚ) ^ p1.1 ≠ 0 := by positivity
      have h3b : (3 : ℚ) ^ p2.1 ≠ 0 := by positivity
      rw [div_eq_div_iff h3a h3b] at hpos_eq
      exact hpos_eq
    have hcross : p1.2 * 3 ^ p2.1 = p2.2 * 3 ^ p1.1 := by exact_mod_cast hcrossQ
    have hm_eq : p1.1 = p2.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiv : 3 ^ p2.1 = 3 ^ p1.1 * 3 ^ (p2.1 - p1.1) := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [hdiv] at hcross
        have hmul : p1.2 * 3 ^ (p2.1 - p1.1) = p2.2 :=
          Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ p1.1) (by linarith)
        have h3dvd : 3 ∣ p2.2 := by
          rw [← hmul]
          exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        exact hnd2 h3dvd
      · have hdiv : 3 ^ p1.1 = 3 ^ p2.1 * 3 ^ (p1.1 - p2.1) := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        rw [hdiv] at hcross
        have hmul : p2.2 * 3 ^ (p1.1 - p2.1) = p1.2 :=
          Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ p2.1) (by linarith)
        have h3dvd : 3 ∣ p1.2 := by
          rw [← hmul]
          exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        exact hnd1 h3dvd
    rw [hm_eq] at hcross
    have hh_eq : p1.2 = p2.2 :=
      Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ p2.1) hcross
    exact Prod.ext hm_eq hh_eq
  refine ⟨n, P.image lift, ?_, ?_⟩
  · intro w hw
    rw [Finset.mem_image] at hw
    rcases hw with ⟨p, hp, rfl⟩
    have hup := hu p hp
    have hle : n2 (u p) ≤ n := Finset.le_sup (f := fun q => n2 (u q)) hp
    refine ⟨?_, ?_, ?_⟩
    · simp [lift, n2_append, n2_replicate_R]; omega
    · simp [lift, hup.2.1]
    · rw [show lift p = List.replicate (n - n2 (u p)) .R ++ u p from rfl, shift_replicate_R]
      obtain ⟨k, hk⟩ := hup.2.2.2.2
      refine ⟨k, ?_⟩
      rw [hk, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  · rw [Finset.sum_image hlift_inj]
    have hterm : ∀ p ∈ P, (1 : ℝ) / (3 ^ m3 (lift p) : ℝ) = (1 : ℝ) / (3 ^ p.1 : ℝ) := by
      intro p hp
      have hup := hu p hp
      simp [lift, m3_append, m3_replicate_R, hup.2.2.1]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_map, Finset.sum_sigma]
    change (M : ℝ) / 4 ≤ ∑ m ∈ Finset.Ico 3 (3 + M), ∑ _h ∈ Hset m, (1 : ℝ) / (3 ^ m : ℝ)
    calc (M : ℝ) / 4
        = ∑ _m ∈ Finset.Ico 3 (3 + M), ((1 : ℝ) / 4) := by
          simp [Finset.sum_const, Nat.card_Ico]; ring
      _ ≤ ∑ m ∈ Finset.Ico 3 (3 + M), ∑ _h ∈ Hset m, (1 : ℝ) / (3 ^ m : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [Finset.mem_Ico] at hm
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc := card_Hset_ge m hm.1
          have h3pos : (0 : ℝ) < (3 ^ m : ℝ) := by positivity
          rw [show ((Hset m).card : ℝ) * (1 / (3 ^ m : ℝ)) = ((Hset m).card : ℝ) / (3 ^ m : ℝ) by ring]
          rw [le_div_iff₀ h3pos]
          linarith

/-! ### 3. Complete Prefix-Free Word Trees -/

private inductive WordTree
  | leaf : WordTree
  | branch : WordTree → WordTree → WordTree → WordTree

private def WordTree.leaves : WordTree → List Word
  | .leaf => [[]]
  | .branch tR tS tT =>
      tR.leaves.map (.R :: ·) ++ tS.leaves.map (.S :: ·) ++ tT.leaves.map (.T :: ·)

private def WordTree.internal : WordTree → List Word
  | .leaf => []
  | .branch tR tS tT =>
      [] :: (tR.internal.map (.R :: ·) ++ tS.internal.map (.S :: ·) ++ tT.internal.map (.T :: ·))

private lemma WordTree.leaves_ne_nil (t : WordTree) : t.leaves ≠ [] := by
  induction t with
  | leaf => simp [WordTree.leaves]
  | branch tR _ _ ihR _ _ => simp [WordTree.leaves, ihR]

private lemma WordTree.leaves_nodup (t : WordTree) : t.leaves.Nodup := by
  induction t with
  | leaf => simp [WordTree.leaves]
  | branch tR tS tT ihR ihS ihT =>
    simp only [WordTree.leaves, List.nodup_append]
    refine ⟨⟨ihR.map (fun _ _ h => (List.cons.inj h).2),
              ihS.map (fun _ _ h => (List.cons.inj h).2), ?_⟩,
            ihT.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    · intro a ha b hb heq
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩; cases heq
    · intro a ha b hb heq
      simp only [List.mem_append, List.mem_map] at ha hb
      rcases hb with ⟨_, _, rfl⟩
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases heq

private lemma WordTree.sum_inv_slope (t : WordTree) :
    (t.leaves.map (fun w => (1 : ℝ) / (slope w : ℝ))).sum = 1 := by
  induction t with
  | leaf => simp [WordTree.leaves, slope]
  | branch tR tS tT ihR ihS ihT =>
    simp only [WordTree.leaves, List.map_append, List.sum_append, List.map_map]
    have hR : (tR.leaves.map ((fun w => (1 : ℝ) / (slope w : ℝ)) ∘ (.R :: ·))).sum = 1 / 2 := by
      have : (tR.leaves.map ((fun w => (1 : ℝ) / (slope w : ℝ)) ∘ (.R :: ·))) =
          (tR.leaves.map (fun w => (1 : ℝ) / (slope w : ℝ))).map (fun x => (1 / 2 : ℝ) * x) := by
        rw [List.map_map]; congr 1; funext w; simp [slope]; ring
      rw [this, List.sum_map_mul_left, List.map_id', ihR, mul_one]
    have hS : (tS.leaves.map ((fun w => (1 : ℝ) / (slope w : ℝ)) ∘ (.S :: ·))).sum = 1 / 3 := by
      have : (tS.leaves.map ((fun w => (1 : ℝ) / (slope w : ℝ)) ∘ (.S :: ·))) =
          (tS.leaves.map (fun w => (1 : ℝ) / (slope w : ℝ))).map (fun x => (1 / 3 : ℝ) * x) := by
        rw [List.map_map]; congr 1; funext w; simp [slope]; ring
      rw [this, List.sum_map_mul_left, List.map_id', ihS, mul_one]
    have hT : (tT.leaves.map ((fun w => (1 : ℝ) / (slope w : ℝ)) ∘ (.T :: ·))).sum = 1 / 6 := by
      have : (tT.leaves.map ((fun w => (1 : ℝ) / (slope w : ℝ)) ∘ (.T :: ·))) =
          (tT.leaves.map (fun w => (1 : ℝ) / (slope w : ℝ))).map (fun x => (1 / 6 : ℝ) * x) := by
        rw [List.map_map]; congr 1; funext w; simp [slope]; ring
      rw [this, List.sum_map_mul_left, List.map_id', ihT, mul_one]
    rw [hR, hS, hT]; norm_num

private def treeOfDepth : ℕ → WordTree
  | 0 => .leaf
  | d + 1 => .branch (treeOfDepth d) (treeOfDepth d) (treeOfDepth d)

private def filterHead (g : Gen) (W : List Word) : List Word :=
  W.filterMap fun w => match w with
    | g' :: rest => if g' = g then some rest else none
    | [] => none

private def treeOfPrefixFree : ℕ → List Word → WordTree
  | 0, _ => .leaf
  | _, [] => .leaf
  | fuel + 1, W =>
      if [] ∈ W then .leaf
      else .branch
        (treeOfPrefixFree fuel (filterHead .R W))
        (treeOfPrefixFree fuel (filterHead .S W))
        (treeOfPrefixFree fuel (filterHead .T W))

private lemma mem_filterHead {g : Gen} {w : Word} {W : List Word} :
    w ∈ filterHead g W ↔ (g :: w) ∈ W := by
  simp only [filterHead, List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, heq⟩
    cases u with
    | nil => simp at heq
    | cons g' rest =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hu
  · intro h
    exact ⟨g :: w, h, by simp⟩

private lemma subset_leaves_treeOfPrefixFree :
    ∀ (fuel : ℕ) (W : List Word),
      (∀ w ∈ W, w.length ≤ fuel) →
      (∀ u ∈ W, ∀ v ∈ W, u <+: v → u = v) →
      ∀ w ∈ W, w ∈ (treeOfPrefixFree fuel W).leaves := by
  intro fuel
  induction fuel with
  | zero =>
    intro W hlen _ w hw
    have h0 : w.length = 0 := Nat.eq_zero_of_le_zero (hlen w hw)
    have hnil : w = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp [treeOfPrefixFree, WordTree.leaves]
  | succ fuel ih =>
    intro W hlen hpf w hw
    cases W with
    | nil => simp at hw
    | cons w0 W' =>
      simp only [treeOfPrefixFree]
      set W1 := w0 :: W'
      split_ifs with hnil
      · have heq : [] = w := hpf [] hnil w hw (List.nil_prefix)
        subst heq
        simp [WordTree.leaves]
      · cases w with
        | nil => exact absurd hw hnil
        | cons g rest =>
          have hlen' : ∀ u ∈ filterHead g W1, u.length ≤ fuel := by
            intro u hu
            rw [mem_filterHead] at hu
            have := hlen (g :: u) hu
            simp at this; omega
          have hpf' : ∀ u ∈ filterHead g W1, ∀ v ∈ filterHead g W1, u <+: v → u = v := by
            intro u hu v hv hp
            rw [mem_filterHead] at hu hv
            have hp' : (g :: u) <+: (g :: v) := by
              rcases hp with ⟨t, rfl⟩; exact ⟨t, rfl⟩
            exact (List.cons.inj (hpf _ hu _ hv hp')).2
          have hrest : rest ∈ (treeOfPrefixFree fuel (filterHead g W1)).leaves :=
            ih (filterHead g W1) hlen' hpf' rest (mem_filterHead.mpr hw)
          cases g with
          | R => simp only [WordTree.leaves, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨rest, hrest, rfl⟩)
          | S => simp only [WordTree.leaves, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨rest, hrest, rfl⟩)
          | T => simp only [WordTree.leaves, List.mem_append, List.mem_map]; exact Or.inr ⟨rest, hrest, rfl⟩

/-! ### 4. Orbit Decomposition along a WordTree -/

private lemma one_mem_klarnerOrbit : (1 : ℕ) ∈ klarnerOrbit 1 := by
  intro S hS; exact hS.1

private lemma evalGenNat_mem_klarnerOrbit (g : Gen) {x : ℕ} (hx : x ∈ klarnerOrbit 1) :
    evalGenNat g x ∈ klarnerOrbit 1 := by
  intro S hS
  have hxS : x ∈ S := hx S hS
  cases g with
  | R => exact (hS.2 x hxS).1
  | S => exact (hS.2 x hxS).2.1
  | T => exact (hS.2 x hxS).2.2

private lemma klarnerOrbit_cases {y : ℕ} (hy : y ∈ klarnerOrbit 1) :
    y = 1 ∨ ∃ g : Gen, ∃ x ∈ klarnerOrbit 1, y = evalGenNat g x := by
  let S : Set ℕ := {z | z = 1 ∨ ∃ g : Gen, ∃ x ∈ klarnerOrbit 1, z = evalGenNat g x}
  have hS : klarnerOrbit 1 ⊆ S := by
    apply Set.sInter_subset_of_mem
    refine ⟨Or.inl rfl, ?_⟩
    intro x hx
    have hxA : x ∈ klarnerOrbit 1 := by
      rcases hx with rfl | ⟨g, u, hu, rfl⟩
      · exact one_mem_klarnerOrbit
      · exact evalGenNat_mem_klarnerOrbit g hu
    exact ⟨Or.inr ⟨.R, x, hxA, rfl⟩, Or.inr ⟨.S, x, hxA, rfl⟩, Or.inr ⟨.T, x, hxA, rfl⟩⟩
  exact hS hy

private lemma klarnerOrbit_cover (t : WordTree) :
    ∀ y ∈ klarnerOrbit 1,
      (∃ v ∈ t.internal, y = evalWordNat v 1) ∨
      (∃ w ∈ t.leaves, ∃ x ∈ klarnerOrbit 1, y = evalWordNat w x) := by
  induction t with
  | leaf =>
    intro y hy
    exact Or.inr ⟨[], by simp [WordTree.leaves], y, hy, rfl⟩
  | branch tR tS tT ihR ihS ihT =>
    intro y hy
    rcases klarnerOrbit_cases hy with rfl | ⟨g, x, hx, rfl⟩
    · exact Or.inl ⟨[], by simp [WordTree.internal], rfl⟩
    · cases g with
      | R =>
        rcases ihR x hx with ⟨v, hv, rfl⟩ | ⟨w, hw, z, hz, rfl⟩
        · exact Or.inl ⟨.R :: v, by simp only [WordTree.internal, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inl (Or.inl ⟨v, hv, rfl⟩)), rfl⟩
        · exact Or.inr ⟨.R :: w, by simp only [WordTree.leaves, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨w, hw, rfl⟩), z, hz, rfl⟩
      | S =>
        rcases ihS x hx with ⟨v, hv, rfl⟩ | ⟨w, hw, z, hz, rfl⟩
        · exact Or.inl ⟨.S :: v, by simp only [WordTree.internal, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inl (Or.inr ⟨v, hv, rfl⟩)), rfl⟩
        · exact Or.inr ⟨.S :: w, by simp only [WordTree.leaves, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨w, hw, rfl⟩), z, hz, rfl⟩
      | T =>
        rcases ihT x hx with ⟨v, hv, rfl⟩ | ⟨w, hw, z, hz, rfl⟩
        · exact Or.inl ⟨.T :: v, by simp only [WordTree.internal, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inr ⟨v, hv, rfl⟩), rfl⟩
        · exact Or.inr ⟨.T :: w, by simp only [WordTree.leaves, List.mem_append, List.mem_map]; exact Or.inr ⟨w, hw, rfl⟩, z, hz, rfl⟩

/-! ### 5. Finitary Counting & Logarithmic Telescoping -/

private noncomputable def cnt (X : ℕ) : ℕ :=
  (klarnerOrbit 1 ∩ Set.Iio X).ncard

private noncomputable def α (X : ℕ) : ℝ :=
  (cnt X : ℝ) / (X : ℝ)

private lemma cnt_le (X : ℕ) : cnt X ≤ X := by
  have hsub : klarnerOrbit 1 ∩ Set.Iio X ⊆ Set.Iio X := Set.inter_subset_right
  have hcard : (Set.Iio X).ncard = X := by
    rw [show Set.Iio X = (Finset.range X : Set ℕ) by ext k; simp]
    rw [Set.ncard_coe_finset, Finset.card_range]
  calc cnt X ≤ (Set.Iio X).ncard := Set.ncard_le_ncard hsub (Set.finite_Iio X)
    _ = X := hcard

private lemma α_nonneg (X : ℕ) : 0 ≤ α X := by
  unfold α; positivity

private lemma α_le_one (X : ℕ) : α X ≤ 1 := by
  unfold α
  by_cases hX : X = 0
  · subst hX; simp
  · rw [div_le_one (by positivity : (0 : ℝ) < (X : ℝ))]
    exact_mod_cast cnt_le X

private lemma cnt_succ_le (m : ℕ) : cnt (m + 1) ≤ cnt m + 1 := by
  have hsub : klarnerOrbit 1 ∩ Set.Iio (m + 1) ⊆ insert m (klarnerOrbit 1 ∩ Set.Iio m) := by
    intro y ⟨hyA, hyLt⟩
    simp only [Set.mem_Iio] at hyLt
    by_cases hym : y = m
    · exact Or.inl hym
    · exact Or.inr ⟨hyA, by simp only [Set.mem_Iio]; omega⟩
  calc cnt (m + 1)
      ≤ (insert m (klarnerOrbit 1 ∩ Set.Iio m)).ncard :=
        Set.ncard_le_ncard hsub ((Set.finite_Iio m).subset Set.inter_subset_right |>.insert m)
    _ ≤ cnt m + 1 := Set.ncard_insert_le m _

private lemma partialDensity_eq_α {X : ℕ} :
    (klarnerOrbit 1).partialDensity Set.univ X = α X := by
  unfold Set.partialDensity α cnt
  have hcard : (Set.univ ∩ Set.Iio X).ncard = X := by
    rw [Set.univ_inter, show Set.Iio X = (Finset.range X : Set ℕ) by ext k; simp]
    rw [Set.ncard_coe_finset, Finset.card_range]
  rw [Set.inter_univ, hcard]

private lemma card_mult_Iio_le (D X : ℕ) (hD : 0 < D) :
    ({y : ℕ | D ∣ y} ∩ Set.Iio X).ncard ≤ X / D + 1 := by
  have hsub : ({y : ℕ | D ∣ y} ∩ Set.Iio X) ⊆
      ((Finset.range (X / D + 1)).image (fun k => D * k) : Set ℕ) := by
    intro y ⟨⟨k, hk⟩, hyLt⟩
    subst hk
    simp only [Set.mem_Iio] at hyLt
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨k, ?_, rfl⟩
    have : k ≤ X / D := by
      rw [Nat.le_div_iff_mul_le hD]
      linarith
    omega
  calc ({y : ℕ | D ∣ y} ∩ Set.Iio X).ncard
      ≤ ((Finset.range (X / D + 1)).image (fun k => D * k) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range (X / D + 1)).image (fun k => D * k)).card := Set.ncard_coe_finset _
    _ ≤ (Finset.range (X / D + 1)).card := Finset.card_image_le
    _ = X / D + 1 := Finset.card_range _

private lemma counting_tree_bound (n : ℕ) (W : Finset Word) (t : WordTree)
    (hW_nice : ∀ w ∈ W, n2 w = n ∧ 2 ^ n ∣ shift w)
    (_hW_sub : ∀ w ∈ W, w ∈ t.leaves)
    (X : ℕ) (hX : ∀ w ∈ t.leaves, slope w ≤ X) :
    α X ≤ (1 : ℝ) / (2 ^ n : ℝ) +
      ((1 + t.internal.length + t.leaves.length : ℕ) : ℝ) / (X : ℝ) +
      ∑ w ∈ t.leaves.toFinset \ W, ((1 : ℝ) / (slope w : ℝ)) * α (X / slope w) := by
  have hXpos : 0 < X := by
    obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil t.leaves t.leaves_ne_nil
    exact lt_of_lt_of_le (slope_pos w0) (hX w0 hw0)
  have hXposR : (0 : ℝ) < (X : ℝ) := by positivity
  let C : Set ℕ := {y : ℕ | 2 ^ n ∣ y}
  let F : Finset ℕ := (t.internal.map (fun v => evalWordNat v 1)).toFinset
  let Trest : Finset Word := t.leaves.toFinset \ W
  -- Partition A ∩ Iio X into C and Cᶜ
  have hpart : cnt X ≤ (C ∩ Set.Iio X).ncard + (klarnerOrbit 1 ∩ Cᶜ ∩ Set.Iio X).ncard := by
    have hsub : klarnerOrbit 1 ∩ Set.Iio X ⊆ (C ∩ Set.Iio X) ∪ (klarnerOrbit 1 ∩ Cᶜ ∩ Set.Iio X) := by
      intro y ⟨hyA, hyLt⟩
      by_cases hyC : y ∈ C
      · exact Or.inl ⟨hyC, hyLt⟩
      · exact Or.inr ⟨⟨hyA, hyC⟩, hyLt⟩
    calc cnt X
        ≤ ((C ∩ Set.Iio X) ∪ (klarnerOrbit 1 ∩ Cᶜ ∩ Set.Iio X)).ncard :=
          Set.ncard_le_ncard hsub
            (((Set.finite_Iio X).subset Set.inter_subset_right).union
              ((Set.finite_Iio X).subset Set.inter_subset_right))
      _ ≤ (C ∩ Set.Iio X).ncard + (klarnerOrbit 1 ∩ Cᶜ ∩ Set.Iio X).ncard :=
          Set.ncard_union_le _ _
  -- Cover A ∩ Cᶜ ∩ Iio X by F ∪ ⋃_{w ∈ Trest} evalWordNat w '' (A ∩ Iio (X / slope w + 1))
  have hcover : klarnerOrbit 1 ∩ Cᶜ ∩ Set.Iio X ⊆
      (F : Set ℕ) ∪ ⋃ w ∈ Trest, evalWordNat w '' (klarnerOrbit 1 ∩ Set.Iio (X / slope w + 1)) := by
    intro y ⟨⟨hyA, hyCc⟩, hyLt⟩
    rcases klarnerOrbit_cover t y hyA with ⟨v, hv, rfl⟩ | ⟨w, hw, x, hxA, rfl⟩
    · left
      simp only [Finset.mem_coe, F, List.mem_toFinset, List.mem_map]
      exact ⟨v, hv, rfl⟩
    · right
      have hwNotW : w ∉ W := by
        intro hwW
        apply hyCc
        have hnice := hW_nice w hwW
        rw [evalWordNat_eq, slope_eq, hnice.1]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hnice.2
      have hwTrest : w ∈ Trest := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw, hwNotW⟩
      simp only [Set.mem_iUnion, Set.mem_image]
      refine ⟨w, hwTrest, x, ⟨hxA, ?_⟩, rfl⟩
      simp only [Set.mem_Iio] at hyLt ⊢
      rw [evalWordNat_eq] at hyLt
      have hmul : x * slope w < X := by rw [mul_comm]; omega
      have hdiv : x ≤ X / slope w := by
        rw [Nat.le_div_iff_mul_le (slope_pos w)]
        omega
      omega
  have hCc_le : (klarnerOrbit 1 ∩ Cᶜ ∩ Set.Iio X).ncard ≤
      F.card + ∑ w ∈ Trest, (cnt (X / slope w) + 1) := by
    have hfinU : (⋃ w ∈ Trest, evalWordNat w '' (klarnerOrbit 1 ∩ Set.Iio (X / slope w + 1))).Finite := by
      apply Set.Finite.biUnion (Finset.finite_toSet Trest)
      intro w _
      exact ((Set.finite_Iio _).subset Set.inter_subset_right).image _
    calc (klarnerOrbit 1 ∩ Cᶜ ∩ Set.Iio X).ncard
        ≤ ((F : Set ℕ) ∪ ⋃ w ∈ Trest,
            evalWordNat w '' (klarnerOrbit 1 ∩ Set.Iio (X / slope w + 1))).ncard :=
          Set.ncard_le_ncard hcover ((Finset.finite_toSet F).union hfinU)
      _ ≤ (F : Set ℕ).ncard +
            (⋃ w ∈ Trest, evalWordNat w '' (klarnerOrbit 1 ∩ Set.Iio (X / slope w + 1))).ncard :=
          Set.ncard_union_le _ _
      _ ≤ F.card + ∑ w ∈ Trest, (evalWordNat w '' (klarnerOrbit 1 ∩ Set.Iio (X / slope w + 1))).ncard := by
          rw [Set.ncard_coe_finset]
          gcongr
          -- finite biUnion ncard bound by induction on Trest
          induction Trest using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            have hun : (⋃ w ∈ insert a s, evalWordNat w '' (klarnerOrbit 1 ∩ Set.Iio (X / slope w + 1))) =
                (evalWordNat a '' (klarnerOrbit 1 ∩ Set.Iio (X / slope a + 1))) ∪
                (⋃ w ∈ s, evalWordNat w '' (klarnerOrbit 1 ∩ Set.Iio (X / slope w + 1))) := by
              ext z; simp
            rw [hun]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ F.card + ∑ w ∈ Trest, (cnt (X / slope w) + 1) := by
          gcongr with w _
          exact (Set.ncard_image_le ((Set.finite_Iio _).subset Set.inter_subset_right)).trans
            (cnt_succ_le (X / slope w))
  have hF_le : F.card ≤ t.internal.length := by
    calc F.card ≤ (t.internal.map (fun v => evalWordNat v 1)).length := List.toFinset_card_le _
      _ = t.internal.length := List.length_map _
  have hTrest_le : Trest.card ≤ t.leaves.length := by
    calc Trest.card ≤ t.leaves.toFinset.card := Finset.card_le_card Finset.sdiff_subset
      _ ≤ t.leaves.length := List.toFinset_card_le _
  have hC_le : (C ∩ Set.Iio X).ncard ≤ X / 2 ^ n + 1 :=
    card_mult_Iio_le (2 ^ n) X (by positivity)
  have hcnt_nat : cnt X ≤ X / 2 ^ n + (1 + t.internal.length + t.leaves.length) +
      ∑ w ∈ Trest, cnt (X / slope w) := by
    have hsum_split : ∑ w ∈ Trest, (cnt (X / slope w) + 1) =
        (∑ w ∈ Trest, cnt (X / slope w)) + Trest.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hcnt_real : (cnt X : ℝ) ≤ (X : ℝ) / (2 ^ n : ℝ) +
      ((1 + t.internal.length + t.leaves.length : ℕ) : ℝ) +
      ∑ w ∈ Trest, (cnt (X / slope w) : ℝ) := by
    have h1 : (cnt X : ℝ) ≤ ((X / 2 ^ n : ℕ) : ℝ) +
        ((1 + t.internal.length + t.leaves.length : ℕ) : ℝ) +
        ∑ w ∈ Trest, (cnt (X / slope w) : ℝ) := by
      exact_mod_cast hcnt_nat
    have h2 : ((X / 2 ^ n : ℕ) : ℝ) ≤ (X : ℝ) / (2 ^ n : ℝ) := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := X) (n := 2 ^ n))
    linarith
  unfold α
  rw [div_le_iff₀ hXposR]
  have hterm_le : ∀ w ∈ Trest,
      (cnt (X / slope w) : ℝ) ≤ ((1 : ℝ) / (slope w : ℝ)) * α (X / slope w) * (X : ℝ) := by
    intro w hw
    have hwL : w ∈ t.leaves := List.mem_toFinset.mp (Finset.mem_sdiff.mp hw).1
    have hleX : slope w ≤ X := hX w hwL
    have hqpos : 0 < X / slope w := Nat.div_pos hleX (slope_pos w)
    have hqposR : (0 : ℝ) < ((X / slope w : ℕ) : ℝ) := by positivity
    have hmul_le : ((slope w : ℝ) * ((X / slope w : ℕ) : ℝ)) ≤ (X : ℝ) := by
      exact_mod_cast Nat.mul_div_le X (slope w)
    have hslpos : (0 : ℝ) < (slope w : ℝ) := by exact_mod_cast slope_pos w
    unfold α
    have hstep : ((1 : ℝ) / (slope w : ℝ)) * ((cnt (X / slope w) : ℝ) / ((X / slope w : ℕ) : ℝ)) * (X : ℝ) =
        (cnt (X / slope w) : ℝ) * ((X : ℝ) / ((slope w : ℝ) * ((X / slope w : ℕ) : ℝ))) := by
      field_simp
    rw [hstep]
    have hratio : 1 ≤ (X : ℝ) / ((slope w : ℝ) * ((X / slope w : ℕ) : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact hmul_le
    nlinarith [Nat.cast_nonneg (α := ℝ) (cnt (X / slope w))]
  have hsum_le : ∑ w ∈ Trest, (cnt (X / slope w) : ℝ) ≤
      (∑ w ∈ Trest, ((1 : ℝ) / (slope w : ℝ)) * α (X / slope w)) * (X : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm_le
  have hdiv_cancel : ((1 : ℝ) / (2 ^ n : ℝ) +
      ((1 + t.internal.length + t.leaves.length : ℕ) : ℝ) / (X : ℝ) +
      ∑ w ∈ Trest, ((1 : ℝ) / (slope w : ℝ)) * α (X / slope w)) * (X : ℝ) =
      (X : ℝ) / (2 ^ n : ℝ) + ((1 + t.internal.length + t.leaves.length : ℕ) : ℝ) +
      (∑ w ∈ Trest, ((1 : ℝ) / (slope w : ℝ)) * α (X / slope w)) * (X : ℝ) := by
    field_simp
  change (cnt X : ℝ) ≤ ((1 : ℝ) / (2 ^ n : ℝ) +
      ((1 + t.internal.length + t.leaves.length : ℕ) : ℝ) / (X : ℝ) +
      ∑ w ∈ Trest, ((1 : ℝ) / (slope w : ℝ)) * α (X / slope w)) * (X : ℝ)
  rw [hdiv_cancel]
  linarith

private lemma telescoping_div_bound (a X₁ X₂ : ℕ) (ha : 1 ≤ a) (hX₁ : a ≤ X₁) :
    ∑ X ∈ Finset.Icc X₁ X₂, (α (X / a) - α X) / (X : ℝ) ≤ (X₁ : ℝ) := by
  have h1 : ∑ X ∈ Finset.Icc X₁ X₂, α (X / a) / (X : ℝ) ≤
      ∑ Y ∈ Finset.Icc (X₁ / a) (X₂ / a), α Y / (Y : ℝ) := by
    have hfiber : ∑ X ∈ Finset.Icc X₁ X₂, α (X / a) / (X : ℝ) =
        ∑ Y ∈ Finset.Icc (X₁ / a) (X₂ / a),
          ∑ X ∈ (Finset.Icc X₁ X₂).filter (fun X => X / a = Y), α (X / a) / (X : ℝ) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro X hX
      rw [Finset.mem_Icc] at hX ⊢
      exact ⟨Nat.div_le_div_right hX.1, Nat.div_le_div_right hX.2⟩
    rw [hfiber]
    apply Finset.sum_le_sum
    intro Y hY
    rw [Finset.mem_Icc] at hY
    have hYpos : 0 < Y := lt_of_lt_of_le (Nat.div_pos hX₁ ha) hY.1
    have hYposR : (0 : ℝ) < (Y : ℝ) := by positivity
    have hcard : ((Finset.Icc X₁ X₂).filter (fun X => X / a = Y)).card ≤ a := by
      have hsub : (Finset.Icc X₁ X₂).filter (fun X => X / a = Y) ⊆
          (Finset.range a).image (fun r => a * Y + r) := by
        intro X hX
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hX ⊢
        refine ⟨X % a, Nat.mod_lt X ha, ?_⟩
        rw [← hX.2]
        exact Nat.div_add_mod X a
      calc ((Finset.Icc X₁ X₂).filter (fun X => X / a = Y)).card
          ≤ ((Finset.range a).image (fun r => a * Y + r)).card := Finset.card_le_card hsub
        _ ≤ (Finset.range a).card := Finset.card_image_le
        _ = a := Finset.card_range a
    have hle_each : ∀ X ∈ (Finset.Icc X₁ X₂).filter (fun X => X / a = Y),
        α (X / a) / (X : ℝ) ≤ α Y / ((a : ℝ) * (Y : ℝ)) := by
      intro X hX
      rw [Finset.mem_filter] at hX
      rw [hX.2]
      have haY_le : a * Y ≤ X := by
        rw [← hX.2]; exact Nat.mul_div_le X a
      have haY_pos : (0 : ℝ) < (a : ℝ) * (Y : ℝ) := by positivity
      exact div_le_div_of_nonneg_left (α_nonneg Y) haY_pos (by exact_mod_cast haY_le)
    calc ∑ X ∈ (Finset.Icc X₁ X₂).filter (fun X => X / a = Y), α (X / a) / (X : ℝ)
        ≤ ∑ _X ∈ (Finset.Icc X₁ X₂).filter (fun X => X / a = Y), α Y / ((a : ℝ) * (Y : ℝ)) :=
          Finset.sum_le_sum hle_each
      _ = (((Finset.Icc X₁ X₂).filter (fun X => X / a = Y)).card : ℝ) * (α Y / ((a : ℝ) * (Y : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a : ℝ) * (α Y / ((a : ℝ) * (Y : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg (α_nonneg Y) (by positivity))
      _ = α Y / (Y : ℝ) := by
          have hapos : (a : ℝ) ≠ 0 := by positivity
          field_simp
  have h2 : ∑ X ∈ Finset.Icc X₁ X₂, (α (X / a) - α X) / (X : ℝ) =
      (∑ X ∈ Finset.Icc X₁ X₂, α (X / a) / (X : ℝ)) - ∑ X ∈ Finset.Icc X₁ X₂, α X / (X : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    congr 1; funext X; ring
  rw [h2]
  have h3 : (∑ Y ∈ Finset.Icc (X₁ / a) (X₂ / a), α Y / (Y : ℝ)) -
      ∑ X ∈ Finset.Icc X₁ X₂, α X / (X : ℝ) ≤
      ∑ Y ∈ Finset.Ico (X₁ / a) X₁, α Y / (Y : ℝ) := by
    -- Split Icc (X₁/a) (X₂/a) into those < X₁ and those ≥ X₁
    have hsub : Finset.Icc (X₁ / a) (X₂ / a) ⊆ Finset.Ico (X₁ / a) X₁ ∪ Finset.Icc X₁ X₂ := by
      intro Y hY
      rw [Finset.mem_Icc] at hY
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
      by_cases hlt : Y < X₁
      · exact Or.inl ⟨hY.1, hlt⟩
      · exact Or.inr ⟨by omega, hY.2.trans (Nat.div_le_self X₂ a)⟩
    have hdisj : Disjoint (Finset.Ico (X₁ / a) X₁) (Finset.Icc X₁ X₂) := by
      rw [Finset.disjoint_left]
      intro Y h1 h2
      rw [Finset.mem_Ico] at h1; rw [Finset.mem_Icc] at h2; omega
    have hle_u : ∑ Y ∈ Finset.Icc (X₁ / a) (X₂ / a), α Y / (Y : ℝ) ≤
        ∑ Y ∈ Finset.Ico (X₁ / a) X₁ ∪ Finset.Icc X₁ X₂, α Y / (Y : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro Y _ _
      exact div_nonneg (α_nonneg Y) (Nat.cast_nonneg Y)
    rw [Finset.sum_union hdisj] at hle_u
    linarith
  have h4 : ∑ Y ∈ Finset.Ico (X₁ / a) X₁, α Y / (Y : ℝ) ≤ (X₁ : ℝ) := by
    calc ∑ Y ∈ Finset.Ico (X₁ / a) X₁, α Y / (Y : ℝ)
        ≤ ∑ _Y ∈ Finset.Ico (X₁ / a) X₁, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro Y hY
          rw [Finset.mem_Ico] at hY
          have hYpos : 1 ≤ Y := le_trans (Nat.div_pos hX₁ ha) hY.1
          have hYge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hYpos
          exact (div_le_one (by linarith)).mpr ((α_le_one Y).trans hYge1)
      _ = ((Finset.Ico (X₁ / a) X₁).card : ℝ) := by simp
      _ ≤ (X₁ : ℝ) := by
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le X₁ (X₁ / a)
  linarith

private lemma sum_inv_sq_le_two (X₁ X₂ : ℕ) (hX₁ : 2 ≤ X₁) :
    ∑ X ∈ Finset.Icc X₁ X₂, (1 : ℝ) / ((X : ℝ) * (X : ℝ)) ≤ 2 := by
  by_cases hle : X₁ ≤ X₂
  · have hstep : ∀ X ∈ Finset.Icc X₁ X₂,
        (1 : ℝ) / ((X : ℝ) * (X : ℝ)) ≤ 1 / ((X - 1 : ℕ) : ℝ) - 1 / (X : ℝ) := by
      intro X hX
      rw [Finset.mem_Icc] at hX
      have hX2 : 2 ≤ X := le_trans hX₁ hX.1
      have hXm1 : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ X by omega)]; simp
      rw [hXm1]
      have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
      have hXm1pos : (0 : ℝ) < (X : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
        linarith
      have heq : 1 / ((X : ℝ) - 1) - 1 / (X : ℝ) = 1 / (((X : ℝ) - 1) * (X : ℝ)) := by
        field_simp; ring
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htel : ∀ k : ℕ, ∑ X ∈ Finset.Icc X₁ (X₁ + k),
        (1 / ((X - 1 : ℕ) : ℝ) - 1 / (X : ℝ)) =
        1 / ((X₁ - 1 : ℕ) : ℝ) - 1 / ((X₁ + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show X₁ + (k + 1) = (X₁ + k) + 1 by omega]
        rw [Finset.sum_Icc_succ_top (by omega)]
        rw [ih]
        simp only [Nat.add_sub_cancel]
        ring
    calc ∑ X ∈ Finset.Icc X₁ X₂, (1 : ℝ) / ((X : ℝ) * (X : ℝ))
        ≤ ∑ X ∈ Finset.Icc X₁ X₂, (1 / ((X - 1 : ℕ) : ℝ) - 1 / (X : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / ((X₁ - 1 : ℕ) : ℝ) - 1 / (X₂ : ℝ) := by
          have := htel (X₂ - X₁)
          rwa [Nat.add_sub_cancel' hle] at this
      _ ≤ 1 / ((X₁ - 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (X₂ : ℝ) := by positivity
          linarith
      _ ≤ 2 := by
          have h1 : (1 : ℝ) ≤ ((X₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ X₁ - 1 by omega)
          have h2 : 1 / ((X₁ - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr h1
          linarith
  · have : Finset.Icc X₁ X₂ = ∅ := Finset.Icc_eq_empty hle
    rw [this]; simp

end KlarnerProof

/-- Does the orbit starting from $1$ have positive lower density? Guy [Gu82] gives this
starting value and the first terms of OEIS A005658. Lagarias [La10, p. 4] states the question
using lower density.
Kalmynin [Ka26, Theorem 3] proves lower density zero for the orbit of every seed set of density
zero. Taking the singleton $\{1\}$ answers the question. Its bounded counting function also
satisfies the hypothesis of [Ka26, Theorem 4], giving natural density zero. -/
public theorem erdos_1134.variants.klarner_seed_one : ¬ 0 < (klarnerOrbit 1).lowerDensity := by
  intro hpos
  -- Step 1: Extract d > 0 and X₀ such that α X ≥ d for all X ≥ X₀
  let d : ℝ := (klarnerOrbit 1).lowerDensity / 2
  have hd : 0 < d := by positivity
  have hlt : d < (klarnerOrbit 1).lowerDensity := by dsimp [d]; linarith
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun b : ℕ => (klarnerOrbit 1).partialDensity Set.univ b) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun b => by rw [KlarnerProof.partialDensity_eq_α]; exact KlarnerProof.α_nonneg b)⟩
  have hev : ∀ᶠ X : ℕ in atTop, d < (klarnerOrbit 1).partialDensity Set.univ X :=
    Filter.eventually_lt_of_lt_liminf hlt hbdd
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  have hα_ge : ∀ X ≥ X₀, d ≤ KlarnerProof.α X := fun X hX => by
    have := hX₀ X hX
    rw [KlarnerProof.partialDensity_eq_α] at this
    exact this.le
  -- Step 2: Choose M large enough that d * (M / 4) ≥ 2, i.e., M ≥ 8 / d
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / d)
  obtain ⟨n, W, hW_prop, hW_sum⟩ := KlarnerProof.exists_large_nice_set M
  -- Build a complete prefix-free tree t containing W
  let fuel : ℕ := W.sup List.length
  have hW_pf : ∀ u ∈ W.toList, ∀ v ∈ W.toList, u <+: v → u = v := by
    intro u hu v hv hp
    rw [Finset.mem_toList] at hu hv
    rcases hp with ⟨rest, rfl⟩
    cases rest with
    | nil => simp
    | cons g rest' =>
      have hnu := (hW_prop u hu).1
      have hnv := (hW_prop (u ++ g :: rest') hv).1
      have hlast : (u ++ g :: rest').getLast? = some .R := (hW_prop _ hv).2.1
      have hlast_rest : (g :: rest').getLast? = some .R := by
        rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil g rest')] at hlast
      have hpos_rest : 0 < KlarnerProof.n2 (g :: rest') :=
        KlarnerProof.n2_pos_of_getLast_R hlast_rest
      rw [KlarnerProof.n2_append] at hnv
      omega
  let t : KlarnerProof.WordTree := KlarnerProof.treeOfPrefixFree fuel W.toList
  have hW_sub : ∀ w ∈ W, w ∈ t.leaves := by
    intro w hw
    apply KlarnerProof.subset_leaves_treeOfPrefixFree fuel W.toList
    · intro u hu
      exact Finset.le_sup (f := List.length) (Finset.mem_toList.mp hu)
    · exact hW_pf
    · exact Finset.mem_toList.mpr hw
  -- Step 3: Set X₁ large enough that X₁ / slope w ≥ max X₀ 1 for all w ∈ t.leaves
  let Smax : ℕ := t.leaves.toFinset.sup KlarnerProof.slope
  let X₁ : ℕ := max 2 (max (Smax * X₀) Smax)
  have hX₁_ge2 : 2 ≤ X₁ := le_max_left _ _
  have hX₁_ge_slope : ∀ w ∈ t.leaves, KlarnerProof.slope w ≤ X₁ := fun w hw => by
    have h1 : KlarnerProof.slope w ≤ Smax :=
      Finset.le_sup (f := KlarnerProof.slope) (List.mem_toFinset.mpr hw)
    exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hX_div_ge : ∀ X ≥ X₁, ∀ w ∈ t.leaves, X₀ ≤ X / KlarnerProof.slope w := by
    intro X hX w hw
    have h1 : KlarnerProof.slope w ≤ Smax :=
      Finset.le_sup (f := KlarnerProof.slope) (List.mem_toFinset.mpr hw)
    rw [Nat.le_div_iff_mul_le (KlarnerProof.slope_pos w)]
    calc X₀ * KlarnerProof.slope w
        ≤ Smax * X₀ := by rw [mul_comm]; exact Nat.mul_le_mul_right X₀ h1
      _ ≤ X₁ := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ X := hX
  -- Step 4: Lower bound on the W-sum for every X ≥ X₁
  have hW_lower : ∀ X ≥ X₁, (2 : ℝ) / (2 ^ n : ℝ) ≤
      ∑ w ∈ W, ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) * KlarnerProof.α (X / KlarnerProof.slope w) := by
    intro X hX
    have hsum1 : d * ((1 : ℝ) / (2 ^ n : ℝ) * ((M : ℝ) / 4)) ≤
        ∑ w ∈ W, ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) * KlarnerProof.α (X / KlarnerProof.slope w) := by
      have hW_sl : ∑ w ∈ W, (1 : ℝ) / (KlarnerProof.slope w : ℝ) =
          (1 : ℝ) / (2 ^ n : ℝ) * ∑ w ∈ W, (1 : ℝ) / (3 ^ KlarnerProof.m3 w : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w hw
        rw [KlarnerProof.slope_eq, (hW_prop w hw).1]
        push_cast; ring
      calc d * ((1 : ℝ) / (2 ^ n : ℝ) * ((M : ℝ) / 4))
          ≤ d * ((1 : ℝ) / (2 ^ n : ℝ) * ∑ w ∈ W, (1 : ℝ) / (3 ^ KlarnerProof.m3 w : ℝ)) := by
            gcongr
        _ = ∑ w ∈ W, ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) * d := by
            rw [← hW_sl, mul_comm, Finset.sum_mul]
        _ ≤ ∑ w ∈ W, ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) * KlarnerProof.α (X / KlarnerProof.slope w) := by
            apply Finset.sum_le_sum
            intro w hw
            gcongr
            exact hα_ge _ (hX_div_ge X hX w (hW_sub w hw))
    have hdM : (2 : ℝ) ≤ d * ((M : ℝ) / 4) := by
      have : 8 < d * (M : ℝ) := by
        rwa [div_lt_iff₀ hd, mul_comm] at hM
      linarith
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc (2 : ℝ) / (2 ^ n : ℝ)
        = (1 : ℝ) / (2 ^ n : ℝ) * 2 := by ring
      _ ≤ (1 : ℝ) / (2 ^ n : ℝ) * (d * ((M : ℝ) / 4)) := by gcongr
      _ = d * ((1 : ℝ) / (2 ^ n : ℝ) * ((M : ℝ) / 4)) := by ring
      _ ≤ _ := hsum1
  -- Step 5: Combine with counting_tree_bound for every X ≥ X₁
  let K : ℕ := 1 + t.internal.length + t.leaves.length
  have hsum_inv_T : ∑ w ∈ t.leaves.toFinset, (1 : ℝ) / (KlarnerProof.slope w : ℝ) = 1 := by
    have hnodup := t.leaves_nodup
    have := t.sum_inv_slope
    rw [← List.sum_toFinset _ hnodup] at this
    exact this
  have hpoint : ∀ X ≥ X₁, (1 : ℝ) / (2 ^ n : ℝ) ≤
      (K : ℝ) / (X : ℝ) +
      ∑ w ∈ t.leaves.toFinset,
        ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) *
          (KlarnerProof.α (X / KlarnerProof.slope w) - KlarnerProof.α X) := by
    intro X hX
    have hcb := KlarnerProof.counting_tree_bound n W t
      (fun w hw => ⟨(hW_prop w hw).1, (hW_prop w hw).2.2⟩) hW_sub X
      (fun w hw => (hX₁_ge_slope w hw).trans hX)
    have hwl := hW_lower X hX
    have hW_sub_fin : W ⊆ t.leaves.toFinset := fun w hw => List.mem_toFinset.mpr (hW_sub w hw)
    have hsplit : ∑ w ∈ t.leaves.toFinset,
        ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) * KlarnerProof.α (X / KlarnerProof.slope w) =
        (∑ w ∈ W, ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) * KlarnerProof.α (X / KlarnerProof.slope w)) +
        ∑ w ∈ t.leaves.toFinset \ W,
          ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) * KlarnerProof.α (X / KlarnerProof.slope w) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hW_sub_fin]
    have hsub_eq : ∑ w ∈ t.leaves.toFinset,
        ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) *
          (KlarnerProof.α (X / KlarnerProof.slope w) - KlarnerProof.α X) =
        (∑ w ∈ t.leaves.toFinset,
          ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) * KlarnerProof.α (X / KlarnerProof.slope w)) -
        KlarnerProof.α X := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_inv_T, one_mul]
    rw [hsub_eq, hsplit]
    dsimp only [K]
    have h2div : (2 : ℝ) / (2 ^ n : ℝ) = 2 * ((1 : ℝ) / (2 ^ n : ℝ)) := by ring
    linarith
  -- Step 6: Divide by X, sum over X ∈ [X₁, X₂], and contradict harmonic divergence
  have hharm_bdd : ∀ X₂ : ℕ,
      (1 : ℝ) / (2 ^ n : ℝ) * ∑ X ∈ Finset.Icc X₁ X₂, (1 : ℝ) / (X : ℝ) ≤
        2 * (K : ℝ) + (X₁ : ℝ) := by
    intro X₂
    rw [Finset.mul_sum]
    have hsum1 : ∑ X ∈ Finset.Icc X₁ X₂, (1 : ℝ) / (2 ^ n : ℝ) * ((1 : ℝ) / (X : ℝ)) ≤
        ∑ X ∈ Finset.Icc X₁ X₂,
          ((K : ℝ) / ((X : ℝ) * (X : ℝ)) +
            ∑ w ∈ t.leaves.toFinset,
              ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) *
                ((KlarnerProof.α (X / KlarnerProof.slope w) - KlarnerProof.α X) / (X : ℝ))) := by
      apply Finset.sum_le_sum
      intro X hX
      rw [Finset.mem_Icc] at hX
      have hXpos : (0 : ℝ) < (X : ℝ) := by
        have : 2 ≤ X := le_trans hX₁_ge2 hX.1
        positivity
      have hp := hpoint X hX.1
      have hmul := mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 1 / (X : ℝ))
      have hrhs : ((K : ℝ) / (X : ℝ) +
          ∑ w ∈ t.leaves.toFinset, ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) *
            (KlarnerProof.α (X / KlarnerProof.slope w) - KlarnerProof.α X)) * (1 / (X : ℝ)) =
          (K : ℝ) / ((X : ℝ) * (X : ℝ)) +
          ∑ w ∈ t.leaves.toFinset, ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) *
            ((KlarnerProof.α (X / KlarnerProof.slope w) - KlarnerProof.α X) / (X : ℝ)) := by
        rw [add_mul, Finset.sum_mul]
        congr 1
        · ring
        · apply Finset.sum_congr rfl; intro w _; ring
      linarith
    rw [Finset.sum_add_distrib] at hsum1
    have hK_bd : ∑ X ∈ Finset.Icc X₁ X₂, (K : ℝ) / ((X : ℝ) * (X : ℝ)) ≤ 2 * (K : ℝ) := by
      have : ∑ X ∈ Finset.Icc X₁ X₂, (K : ℝ) / ((X : ℝ) * (X : ℝ)) =
          (K : ℝ) * ∑ X ∈ Finset.Icc X₁ X₂, (1 : ℝ) / ((X : ℝ) * (X : ℝ)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro X _; ring
      rw [this]
      have hsq := KlarnerProof.sum_inv_sq_le_two X₁ X₂ hX₁_ge2
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    have hT_bd : ∑ X ∈ Finset.Icc X₁ X₂, ∑ w ∈ t.leaves.toFinset,
        ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) *
          ((KlarnerProof.α (X / KlarnerProof.slope w) - KlarnerProof.α X) / (X : ℝ)) ≤ (X₁ : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ w ∈ t.leaves.toFinset, ∑ X ∈ Finset.Icc X₁ X₂,
            ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) *
              ((KlarnerProof.α (X / KlarnerProof.slope w) - KlarnerProof.α X) / (X : ℝ))
          = ∑ w ∈ t.leaves.toFinset, ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) *
              ∑ X ∈ Finset.Icc X₁ X₂,
                (KlarnerProof.α (X / KlarnerProof.slope w) - KlarnerProof.α X) / (X : ℝ) := by
            apply Finset.sum_congr rfl; intro w _; rw [Finset.mul_sum]
        _ ≤ ∑ w ∈ t.leaves.toFinset, ((1 : ℝ) / (KlarnerProof.slope w : ℝ)) * (X₁ : ℝ) := by
            apply Finset.sum_le_sum
            intro w hw
            gcongr
            have hwL := List.mem_toFinset.mp hw
            exact KlarnerProof.telescoping_div_bound (KlarnerProof.slope w) X₁ X₂
              (KlarnerProof.slope_pos w) (hX₁_ge_slope w hwL)
        _ = (X₁ : ℝ) := by
            rw [← Finset.sum_mul, hsum_inv_T, one_mul]
    linarith
  -- Harmonic series diverges
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop] at hdiv
  let B : ℝ := (2 ^ n : ℝ) * (2 * (K : ℝ) + (X₁ : ℝ)) +
      (∑ k ∈ Finset.range X₁, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) + 1
  obtain ⟨N, hN⟩ := (hdiv B).exists
  have hle_sum : ∑ k ∈ Finset.range (max N X₁), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      (∑ k ∈ Finset.range X₁, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) +
      ∑ X ∈ Finset.Icc X₁ (max N X₁ + 1), (1 : ℝ) / (X : ℝ) := by
    have hsplit : ∑ k ∈ Finset.range (max N X₁), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
        (∑ k ∈ Finset.range X₁, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) +
        ∑ k ∈ Finset.Ico X₁ (max N X₁), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (le_max_right N X₁)]
    rw [hsplit]
    gcongr
    have hshift : ∑ k ∈ Finset.Ico X₁ (max N X₁), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
        ∑ X ∈ Finset.Ico (X₁ + 1) (max N X₁ + 1), (1 : ℝ) / (X : ℝ) := by
      apply Finset.sum_bij (fun k _ => k + 1)
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro a _ b _ h; omega
      · intro X hX; rw [Finset.mem_Ico] at hX; exact ⟨X - 1, by rw [Finset.mem_Ico]; omega, by omega⟩
      · intro k _; rfl
    rw [hshift]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro X hX; rw [Finset.mem_Ico] at hX; rw [Finset.mem_Icc]; omega
    · intro X _ _; positivity
  have hN' : B ≤ ∑ k ∈ Finset.range (max N X₁), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have hNcast : B ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hN
    calc B ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := hNcast
      _ ≤ ∑ k ∈ Finset.range (max N X₁), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N X₁))
          intro k _ _; positivity
  have hbd := hharm_bdd (max N X₁ + 1)
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hbd' : ∑ X ∈ Finset.Icc X₁ (max N X₁ + 1), (1 : ℝ) / (X : ℝ) ≤
      (2 ^ n : ℝ) * (2 * (K : ℝ) + (X₁ : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hbd h2pos.le
    have hlhs : (2 ^ n : ℝ) * ((1 : ℝ) / (2 ^ n : ℝ) *
        ∑ X ∈ Finset.Icc X₁ (max N X₁ + 1), (1 : ℝ) / (X : ℝ)) =
        ∑ X ∈ Finset.Icc X₁ (max N X₁ + 1), (1 : ℝ) / (X : ℝ) := by
      field_simp
    linarith
  dsimp only [B] at hN'
  linarith

end Erdos1134
