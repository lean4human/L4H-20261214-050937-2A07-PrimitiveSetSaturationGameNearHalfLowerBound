import Target
import GameCorrespondence
import Erdos872R177.Main

/-
The supporting proof is adapted from Om Buddhdev’s Erdős 872 formalization.
Source revision 8d0da3cd6495dd1f5cad36f4a74a0ddcbf460976.

MIT License

Copyright (c) 2026 Om Buddhdev

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Filter
open Erdos872R177

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (frozenLength n : ℝ) ≥ (1 - ε) * (n : ℝ) / 2
  intro h
  have hlinear : ∀ᶠ n : ℕ in atTop, (frozenLength n : ℝ) ≥ (1 / 4 : ℝ) * n := by
    filter_upwards [h (1 / 2) (by norm_num)] with n hn
    convert hn using 1
    ring
  have hsmall : ∀ᶠ n : ℕ in atTop, Erdos872.originalRatio L n < (1 / 4 : ℝ) :=
    (tendsto_order.1 Erdos872.main).2 _ (by norm_num)
  have hpositive : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  obtain ⟨n, hlarge, hsmall, hnonzero⟩ := (hlinear.and (hsmall.and hpositive)).exists
  rw [frozenLength_eq_L] at hlarge
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnonzero
  change (L n : ℝ) / (n : ℝ) < 1 / 4 at hsmall
  exact (not_lt_of_ge hlarge) ((div_lt_iff₀ hnreal).mp hsmall)
