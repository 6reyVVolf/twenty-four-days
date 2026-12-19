/-
The finite tests for the two sharp upper bounds. All functions run in the
kernel. CertWords, CertGraph and CertInput prove what they mean.
-/
import LookAndSay.PeriodicTable
open LookAndSay
namespace SharpDays

-- Three scores stored with an offset, as the three low base-million digits.
def base : Nat := 400000
def unitK : Nat := 10^26
def pick (w i : Nat) := (w / (1000000 ^ i)) % 1000000
def zeroW : Nat := 400000400000400000

-- A row has a lookup key, a score and a list of early species hits.
-- Each hit encodes 100 * remaining steps to day 24 + species index.
abbrev Row := Nat × Nat × List Nat
abbrev Tbl := Tree Row

noncomputable def hits (n : Nat) : List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat)
    (fun s => List.rec [] (fun p _ ih => idxK p :: ih) (atomsK s))
    (fun t f s => List.rec [] (fun p _ ih =>
      cond (isSp p) (((t+1)*100 + idxK p) :: ih) (appK (f (lookK p)) ih)) (atomsK s)) n

noncomputable def shape (r : Row) : Bool :=
  cond (setS 15 (decl r.1)) (leqK (hits 15 (decl r.1)) r.2.2) false

def lag (b : Bool) := cond b 261 235
def scale (b : Bool) := cond b (2*10^15) (10^15)
def center (b : Bool) (j : Nat) := cond b (2 * rounded j) (printed j)
def lower (b : Bool) (j : Nat) := center b j - ulp j
def upper (b : Bool) (j : Nat) := center b j + ulp j
def special (b : Bool) (j : Nat) := cond b (cond (j.beq 42) 2 0) (cond (j.beq 79) 1 0)
def fee (j : Nat) := ulp j * unitK
noncomputable def card (t : Nat) (hs : List Nat) := sumK (fun a => stot (a/100 + t) (a%100)) hs
noncomputable def num (j t : Nat) (hs : List Nat) := sumK (fun a => scnt j (a/100 + t) (a%100)) hs

def valueTest (b : Bool) (j w c t : Nat) : Bool :=
  cond (Nat.ble (lower b j * t + pick w 0 * fee j) (scale b * c + base * fee j))
    (Nat.ble (scale b * c + pick w (special b j) * fee j) (upper b j * t + base * fee j)) false
noncomputable def amount (b : Bool) (j : Nat) (r : Row) : Bool :=
  valueTest b j r.2.1 (num j (lag b) r.2.2) (card (lag b) r.2.2)

noncomputable def treeAll (t : Tbl) (f : Row → Bool) : Bool :=
  Tree.rec true (fun _ _ v _ l r => cond (f v) (cond l r false) false) t

-- A grammar state remembers position parity, the previous run symbol,
-- the previous even-position symbol and one of three termination modes.
abbrev G := Nat × Nat × Nat × Nat
def initG : G := (1,0,0,0)
def endG (g : G) := g.1.beq 1 && g.2.2.2.beq 2
def touch (p c : Nat) := !(p.beq 1 && c.beq 1)
def can (g : G) (c d : Nat) :=
  okc g.1 c && dif d g.2.1 && (!touch g.1 c || dif d g.2.2.1)
def stepG (g : G) (c d : Nat) : G :=
  (nxt g.1 c, d, cond (touch g.1 c) d g.2.2.1,
    cond (g.2.2.2.beq 0 && c.beq 2 && d.beq 2) 1 2)

abbrev Levels := List (Nat × Nat)
def zeroL : Levels := List.replicate 7 (0,0)
def state (g : G) (lv : Levels) (buf : List Nat) : St :=
  ((g.1,g.2.1) :: (g.2.2.1,g.2.2.2) :: lv, buf)
noncomputable def restore (r : Row) := unflat 9 (decl r.1)

-- Validate every output piece, with a numeric label at each of three coordinates.
-- Passing to the tail in this fold gives the required amount for that tail.
noncomputable def fits (ws : Tbl) (ps : List (List Nat)) (a b : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun x y z k =>
      cond ((pick b 0 + k).ble (pick a 0 + x))
        (cond ((pick b 1 + k).ble (pick a 1 + y))
          ((pick b 2 + k).ble (pick a 2 + z)) false) false)
    (fun p _ ih x y z k =>
      Option.casesOn (ws.find (encl p)) false (fun r =>
        cond (leqK p (decl r.1)) (ih (x + pick r.2.1 0) (y + pick r.2.1 1)
          (z + pick r.2.1 2) (k+base)) false)) ps 0 0 0 0

noncomputable def link (ts ws : Tbl) (a : Nat) (ps : List (List Nat)) (s : St) : Bool :=
  Option.casesOn (ts.find (encs s.1 s.2)) false (fun r =>
    cond (steqK s.1 (restore r).1)
      (cond (leqK s.2 (restore r).2) (fits ws ps a r.2.1) false) false)

def choices : List (Nat × Nat) := [(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(3,4)]

noncomputable def edge (ts ws : Tbl) (a : Nat) (g : G) (lv : Levels) (buf : List Nat)
    (cd : Nat × Nat) : Bool :=
  cond (can g cd.1 cd.2)
    (cond (cd.2.beq 4)
      (link ts ws a (atomsK (appK buf (flushAK lv [cd.1,4])))
        (state (stepG g cd.1 4) zeroL []))
      (Prod.casesOn (motive := fun _ => Bool) (feedLK lv [cd.1, cd.2]) fun lv' out =>
        Prod.casesOn (motive := fun _ => Bool) (stripAllK (appK buf out)) fun ps left =>
          link ts ws a ps (state (stepG g cd.1 cd.2) lv' left)))
    true
noncomputable def vertex (ts ws : Tbl) (a : Nat) (g : G) (lv : Levels) (buf : List Nat) : Bool :=
  cond (cond (endG g) (fits ws (atomsK (appK buf (flushAK lv []))) a zeroW) true)
    (allK choices (edge ts ws a g lv buf)) false

noncomputable def checks (ts ws : Tbl) (r : Row) : Bool :=
  List.casesOn (restore r).1 false (fun pd t => List.casesOn t false (fun zm lv =>
    vertex ts ws r.2.1 (pd.1,pd.2,zm.1,zm.2) lv (restore r).2))

end SharpDays
