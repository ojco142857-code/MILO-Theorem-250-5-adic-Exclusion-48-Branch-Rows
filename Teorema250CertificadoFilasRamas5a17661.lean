import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD

/-!
# Teorema #250 del Índice Maestro de MILO — Extracto puro (`branch_row_ok`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/Codigo01_MILO661_Bloque2_C34_Coeficientes_Ramas.lean`, líneas 220–228
(Código #1, Bloque Modular 2, familia infinita `L = 5^a · 17 · 661`, `a ≥ 1`, Nivel 3 `N3`).

Enunciado:
Para todo par `(ch, isAI) ∈ branchCases` (los 6 bloques BR/AI en los tres cambios
`ch ∈ {5, 17, 661}`) y toda fila `ab ∈ branchRows ch isAI` (48 filas en total),
se cumple `rowOK ab`: `divisor ab ≠ 0`, factorización exacta `ab = g · reduced ab`,
coprimalidad `Int.gcd u v = 1` y obstrucción 5-ádica `norm2 (u, v) % 625 ≠ 0`.
-/

namespace MILO.CierreFamilia_5a_17_661.Bloque2

abbrev G (R : Type*) := R × R

def gm {R : Type*} [CommRing R] (z w : G R) : G R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gc {R : Type*} [CommRing R] (z : G R) : G R := (z.1, -z.2)

def gp {R : Type*} [CommRing R] (z : G R) : Nat → G R
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

def orient {R : Type*} [CommRing R] (z : G R) (b : Bool) : G R :=
  if b then gc z else z

def signsB : List Bool := [false, true]

def inList {R : Type*} [DecidableEq R] (x : R) (xs : List R) : Bool :=
  xs.any fun y => decide (x = y)

def N : Int := 17 ^ 2 * 661 ^ 2

def divisor (ab : G Int) : Int := Int.gcd ab.1 ab.2
def reduced (ab : G Int) : G Int := (ab.1 / divisor ab, ab.2 / divisor ab)
def norm2 (z : G Int) : Int := z.1 ^ 2 + z.2 ^ 2

abbrev rowOK (ab : G Int) : Prop :=
  let g := divisor ab
  let u := (reduced ab).1
  let v := (reduced ab).2
  g ≠ 0 ∧ ab.1 = g * u ∧ ab.2 = g * v ∧ Int.gcd u v = 1 ∧
    norm2 (u, v) % 625 ≠ 0

def strip5Aux : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if n ≠ 0 ∧ n % 5 = 0 then strip5Aux fuel (n / 5) else n

def free5 (n : Nat) : Nat := strip5Aux 32 n

def qExact : G Int := gp (1, 4) 4
def rExact : G Int := gp (6, 25) 4

def branchPair (ch : Nat) (isAI e f : Bool) : G Int :=
  if ch = 5 then
    let z := gm (orient qExact e) (orient rExact f)
    if isAI then (0, z.1) else (z.2, 0)
  else
    let z := orient (if ch = 17 then qExact else rExact) e
    let w := orient (if ch = 17 then rExact else qExact) f
    if isAI then (z.2 * w.1, -z.2 * w.2)
    else (z.1 * w.2, z.1 * w.1)

def branchRows (ch : Nat) (isAI : Bool) : List (G Int) :=
  signsB.flatMap fun e => signsB.flatMap fun f =>
    ([1, -1] : List Int).map fun sg =>
      let v := branchPair ch isAI e f
      (v.1, v.2 - sg * N)

def branchCases : List (Nat × Bool) :=
  [(5, false), (5, true), (17, false), (17, true), (661, false), (661, true)]

def branchFreeValues (ch : Nat) (isAI : Bool) : List Nat :=
  if ch = 5 then
    if isAI then [1] else [15966847845338161, 30000259274522161]
  else if ch = 17 then
    if isAI then [986927644836289, 5520531981362161]
    else [55713107473, 163223811622321]
  else
    if isAI then [975401732037889, 4955762254240561]
    else [424422769, 514985269]

def branchCaseOK (ch : Nat) (isAI : Bool) : Bool :=
  (branchRows ch isAI).all fun ab =>
    decide (rowOK ab) &&
    inList (free5 (norm2 (reduced ab)).natAbs) (branchFreeValues ch isAI)

private theorem branch_5_false : branchCaseOK 5 false = true := by decide
private theorem branch_5_true : branchCaseOK 5 true = true := by decide
private theorem branch_17_false : branchCaseOK 17 false = true := by decide
private theorem branch_17_true : branchCaseOK 17 true = true := by decide
private theorem branch_661_false : branchCaseOK 661 false = true := by decide
private theorem branch_661_true : branchCaseOK 661 true = true := by decide

private theorem branch_certificate_puro :
    branchCases.all (fun (c, b) => branchCaseOK c b) = true := by
  simp [branchCases, branch_5_false, branch_5_true, branch_17_false,
        branch_17_true, branch_661_false, branch_661_true]

theorem branch_row_ok (ch : Nat) (isAI : Bool)
    (hc : (ch, isAI) ∈ branchCases) (ab : G Int)
    (hr : ab ∈ branchRows ch isAI) : rowOK ab := by
  have h := (List.all_eq_true.mp branch_certificate_puro) (ch, isAI) hc
  have h' := (List.all_eq_true.mp h) ab hr
  have h'' : decide (rowOK ab) = true ∧
      inList (free5 (norm2 (reduced ab)).natAbs) (branchFreeValues ch isAI) = true := by
    simpa only [Bool.and_eq_true] using h'
  exact of_decide_eq_true h''.1

#print axioms branch_row_ok

end MILO.CierreFamilia_5a_17_661.Bloque2
