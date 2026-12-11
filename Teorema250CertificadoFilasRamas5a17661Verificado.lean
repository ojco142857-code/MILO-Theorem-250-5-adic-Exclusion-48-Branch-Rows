import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Teorema250CertificadoFilasRamas5a17661

/-!
# Teorema #250 de MILO — Certificado 5-ádico de las 48 filas de ramas BR/AI en la familia L = 5^a · 17 · 661 (`branch_row_ok`)
# Objetivo Lake verificado con los 4 motores estructurales y Teorema Maestro

Proyecto MILO — Cuadrados Mágicos de Cuadrados Perfectos 3×3 (dominio estrictamente positivo +z² > 0).
Código #1, Bloque Modular 2, familia infinita `L = 5^a · 17 · 661` (`a ≥ 1`) en el Nivel 3 (`N3`).
-/

namespace MILO.CierreFamilia_5a_17_661.Bloque2

/-- **Motor 1 — Cobertura exacta de las 48 filas (6 bloques × 8 filas) y normas gaussianas base:**
Certifica la cardinalidad exacta del espacio de ramas y las normas de los bloques `qExact`, `rExact` y `N`:
1. `branchCases.length = 6` y total `(branchCases.map (fun p => (branchRows p.1 p.2).length)).sum = 48`;
2. Cada bloque `(ch, isAI) ∈ branchCases` contiene exactamente `8` filas;
3. `qExact = (161, -240)` con `norm2 qExact = 17^4 = 83521`,
   `rExact = (256921, -353400)` con `norm2 rExact = 661^4 = 190899960241`,
   y `N = 17^2 * 661^2 = 126270169`. -/
theorem cobertura_y_conteo_48_filas_ramas_250 :
    branchCases.length = 6 ∧
    (branchCases.map (fun p => (branchRows p.1 p.2).length)).sum = 48 ∧
    (∀ p ∈ branchCases, (branchRows p.1 p.2).length = 8) ∧
    (qExact = (161, -240) ∧ norm2 qExact = 17 ^ 4) ∧
    (rExact = (256921, -353400) ∧ norm2 rExact = 661 ^ 4) ∧
    N = 126270169 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro p hp
  simp only [branchCases, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem primitive_norm_250 (u v X Y : Int)
    (huv : Int.gcd u v = 1) (hXY : Int.gcd X Y = 1)
    (hlin : u * X + v * Y = 0) : X ^ 2 + Y ^ 2 = u ^ 2 + v ^ 2 := by
  let m := Int.gcdA u v
  let n := Int.gcdB u v
  have hb : u * m + v * n = 1 := by
    simpa [m, n, huv] using (Int.gcd_eq_gcd_ab u v).symm
  let t := m * Y - n * X
  have hx : X = -v * t := by
    dsimp [t]; linear_combination m * hlin - X * hb
  have hy : Y = u * t := by
    dsimp [t]; linear_combination n * hlin - Y * hb
  let A := Int.gcdA X Y
  let B := Int.gcdB X Y
  have hbez : X * A + Y * B = 1 := by
    simpa [A, B, hXY] using (Int.gcd_eq_gcd_ab X Y).symm
  let w := -v * A + u * B
  have htw : t * w = 1 := by
    dsimp [w]; linear_combination hbez - A * hx - B * hy
  have htw2 : (t * t) * (w * w) = 1 := by
    calc (t * t) * (w * w) = (t * w) * (t * w) := by ring
      _ = 1 := by simp [htw]
  have ht : t * t = 1 := Int.eq_one_of_mul_eq_one_right (mul_self_nonneg t) htw2
  calc X ^ 2 + Y ^ 2 = (u ^ 2 + v ^ 2) * (t * t) := by
        linear_combination (X - v * t) * hx + (Y + u * t) * hy
    _ = u ^ 2 + v ^ 2 := by rw [ht, mul_one]

private theorem pow5_dvd625_250 (a : Nat) (ha : 1 ≤ a) : (625 : Int) ∣ (5 : Int) ^ (4 * a) := by
  refine ⟨(5 : Int) ^ (4 * (a - 1)), ?_⟩
  have he : 4 * a = 4 + 4 * (a - 1) := by omega
  rw [he, pow_add]
  norm_num

/-- **Motor 2 — Puente de ortogonalidad primitiva y exclusión infinita para todo `a ≥ 1`:**
Conecta el Teorema `#250` (`branch_row_ok`) con la obstrucción 5-ádica `625 ∣ 5^(4a)`:
para todo `a ≥ 1`, todo par primitivo `(X, Y)` con `X² + Y² = 5^(4a)` y cualquiera de las
48 filas `ab ∈ branchRows ch isAI` (`(ch, isAI) ∈ branchCases`), la relación ortogonal
`ab.1 * X + ab.2 * Y = 0` conduce a contradicción (`False`). -/
theorem puente_ortogonalidad_y_exclusion_infinita_250
    (a : Nat) (ha : 1 ≤ a) (X Y : Int)
    (hXY : Int.gcd X Y = 1) (hpow : X ^ 2 + Y ^ 2 = (5 : Int) ^ (4 * a))
    (ch : Nat) (isAI : Bool) (hc : (ch, isAI) ∈ branchCases)
    (ab : G Int) (hr : ab ∈ branchRows ch isAI)
    (hlin : ab.1 * X + ab.2 * Y = 0) : False := by
  have hrow := branch_row_ok ch isAI hc ab hr
  change divisor ab ≠ 0 ∧ ab.1 = divisor ab * (reduced ab).1 ∧
    ab.2 = divisor ab * (reduced ab).2 ∧
    Int.gcd (reduced ab).1 (reduced ab).2 = 1 ∧
    norm2 (reduced ab) % 625 ≠ 0 at hrow
  rcases hrow with ⟨hg, hα, hβ, huv, hmod⟩
  have hp : divisor ab * ((reduced ab).1 * X + (reduced ab).2 * Y) = 0 := by
    linear_combination hlin - X * hα - Y * hβ
  have he := primitive_norm_250 (reduced ab).1 (reduced ab).2 X Y huv hXY
    ((mul_eq_zero.mp hp).resolve_left hg)
  have hn : norm2 (reduced ab) = (5 : Int) ^ (4 * a) := he.symm.trans hpow
  rw [hn] at hmod
  exact hmod (Int.emod_eq_zero_of_dvd (pow5_dvd625_250 a ha))

/-- **Motor 3 — Necesidad estricta de las hipótesis (`a ≥ 1` y `gcd X Y = 1`) y auditoría 5-libre:**
1. Necesidad de `a ≥ 1`: para `a = 0`, el par primitivo `(X, Y) = (1, 0)` satisface
   `X² + Y² = 5^(4·0) = 1` y es ortogonal a la fila reducida `(0, -1)` del bloque `(5, AI)`.
2. Necesidad de `gcd X Y = 1`: para `a = 1`, el par no primitivo `(X, Y) = (25, 0)` satisface
   `X² + Y² = 5^4 = 625` y es ortogonal a `(0, -1)` (con `gcd 25 0 = 25 ≠ 1`).
3. Auditoría 5-libre: todos los valores listados en `branchFreeValues ch isAI` sobre los 6 bloques
   satisfacen `n % 5 ≠ 0`. -/
theorem necesidad_hipotesis_y_obstruccion_625_250 :
    (Int.gcd (1 : Int) 0 = 1 ∧ (1 : Int) ^ 2 + 0 ^ 2 = (5 : Int) ^ (4 * 0) ∧
      (0 : Int) * 1 + (-1) * 0 = 0) ∧
    (Int.gcd (25 : Int) 0 = 25 ∧ (25 : Int) ^ 2 + 0 ^ 2 = (5 : Int) ^ (4 * 1) ∧
      (0 : Int) * 25 + (-1) * 0 = 0) ∧
    branchCases.all (fun p => (branchFreeValues p.1 p.2).all (fun n => decide (n % 5 ≠ 0))) = true := by
  refine ⟨⟨by decide, by norm_num, by norm_num⟩,
          ⟨by decide, by norm_num, by norm_num⟩,
          by decide⟩

/-- **Motor 4 — Testigos representativos exactos de los 6 bloques `(ch, isAI)`:**
Certifica la primera fila reducida y su residuo no nulo módulo `625` en cada uno de los 6 bloques
`(5, BR)`, `(5, AI)`, `(17, BR)`, `(17, AI)`, `(661, BR)` y `(661, AI)`. -/
theorem testigos_representativos_6_bloques_250 :
    (reduced (branchPair 5 false false false |>.1, (branchPair 5 false false false).2 - N) =
      (-118558440, -126270169) ∧
      norm2 (-118558440, -126270169) % 625 = 286) ∧
    (reduced (branchPair 5 true false false |>.1, (branchPair 5 true false false).2 - N) =
      (0, -1) ∧
      norm2 (0, -1) % 625 = 1) ∧
    (reduced (branchPair 17 false false false |>.1, (branchPair 17 false false false).2 - N) =
      (-7112175, -10613236) ∧
      norm2 (-7112175, -10613236) % 625 = 446) ∧
    (reduced (branchPair 17 true false false |>.1, (branchPair 17 true false false).2 - N) =
      (-8808720, -30155167) ∧
      norm2 (-8808720, -30155167) % 625 = 39) ∧
    (reduced (branchPair 661 false false false |>.1, (branchPair 661 false false false).2 - N) =
      (-13335, -18362) ∧
      norm2 (-13335, -18362) % 625 = 269) ∧
    (reduced (branchPair 661 true false false |>.1, (branchPair 661 true false false).2 - N) =
      (-8128200, -30155167) ∧
      norm2 (-8128200, -30155167) % 625 = 389) := by
  decide

/-- **Teorema Maestro — Teorema #250 de MILO (`branch_row_ok`):**
Unifica el Teorema `#250` (`branch_row_ok`) con la cobertura exacta de las 48 filas (6 bloques × 8),
la exclusión infinita para todo `a ≥ 1` en la familia `L = 5^a · 17 · 661`, la necesidad de
hipótesis (`a ≥ 1`, `gcd X Y = 1`) y la certificación 5-libre de los 6 bloques. -/
theorem teorema_250_maestro_certificado_filas_ramas_5a_17_661 :
    (∀ ch isAI, (ch, isAI) ∈ branchCases → ∀ ab, ab ∈ branchRows ch isAI → rowOK ab) ∧
    (branchCases.length = 6 ∧ (branchCases.map (fun p => (branchRows p.1 p.2).length)).sum = 48) ∧
    (∀ a, 1 ≤ a → ∀ X Y : Int, Int.gcd X Y = 1 → X ^ 2 + Y ^ 2 = (5 : Int) ^ (4 * a) →
      ∀ ch isAI, (ch, isAI) ∈ branchCases → ∀ ab, ab ∈ branchRows ch isAI →
      ab.1 * X + ab.2 * Y = 0 → False) ∧
    branchCases.all (fun p => (branchFreeValues p.1 p.2).all (fun n => decide (n % 5 ≠ 0))) = true := by
  refine ⟨fun ch isAI hc ab hr => branch_row_ok ch isAI hc ab hr,
          ⟨cobertura_y_conteo_48_filas_ramas_250.1, cobertura_y_conteo_48_filas_ramas_250.2.1⟩,
          fun a ha X Y hXY hpow ch isAI hc ab hr hlin =>
            puente_ortogonalidad_y_exclusion_infinita_250 a ha X Y hXY hpow ch isAI hc ab hr hlin,
          necesidad_hipotesis_y_obstruccion_625_250.2.2⟩

#print axioms branch_row_ok
#print axioms cobertura_y_conteo_48_filas_ramas_250
#print axioms puente_ortogonalidad_y_exclusion_infinita_250
#print axioms necesidad_hipotesis_y_obstruccion_625_250
#print axioms testigos_representativos_6_bloques_250
#print axioms teorema_250_maestro_certificado_filas_ramas_5a_17_661

end MILO.CierreFamilia_5a_17_661.Bloque2
