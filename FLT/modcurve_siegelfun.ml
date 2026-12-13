(* ========================================================================= *)
(* The Siegel functions. The integers r and s enter as Cx(real_of_int r) and *)
(* Cx(real_of_int s), the level N as Cx(&N). The infinite product over n is  *)
(* written as the limit (lim sequentially) of the finite products cproduct   *)
(* (0..m) as m tends to infinity; on the upper half plane the product        *)
(* converges absolutely and the two agree. Definition: siegel_fun. The file  *)
(* needs only Multivariate/transcendentals.ml.                               *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;

(* ------------------------------------------------------------------------- *)
(* The Siegel function.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The Siegel function of level N and index (r,s) at z: the three prefactors *)
(* times the limit of the finite products over n = 0..m of (1 - q^(n+1) u)   *)
(* (1 - q^(n+1) / u), q = cexp(2 pi i z), u = cexp(2 pi i (r z + s) / N)     *)
(* (siegel_fun).                                                             *)

let siegel_fun = new_definition
 `siegel_fun (N:num) (r:int) (s:int) (z:complex) =
    --cexp(Cx pi * ii * Cx(real_of_int s) * (Cx(real_of_int r) - Cx(&N)) /
           Cx(&N) pow 2) *
    cexp(Cx pi * ii * ((Cx(real_of_int r) / Cx(&N)) pow 2 -
                       Cx(real_of_int r) / Cx(&N) + Cx(&1) / Cx(&6)) * z) *
    (Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                   (Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N))) *
    lim sequentially
     (\m. cproduct (0..m)
       (\n. (Cx(&1) - cexp(Cx(&2) * Cx pi * ii * z) pow (n + 1) *
                      cexp(Cx(&2) * Cx pi * ii *
                           (Cx(real_of_int r) * z + Cx(real_of_int s)) /
                           Cx(&N))) *
            (Cx(&1) - cexp(Cx(&2) * Cx pi * ii * z) pow (n + 1) *
                      inv(cexp(Cx(&2) * Cx pi * ii *
                               (Cx(real_of_int r) * z + Cx(real_of_int s)) /
                               Cx(&N))))))`;;
