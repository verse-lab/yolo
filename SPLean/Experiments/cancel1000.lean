

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

import SPLean.Theories.WP1
import SPLean.Theories.Lang
import SPLean.Theories.ArraysFun


import Std.Data.TreeMap.Basic

section find_index

open Theories prim val trm



/- First we put simple triple lemmas into our hint data base
   Those lemmas tell how to symbolically advance basic language instructions -/

#hint_xapp triple_get
#hint_xapp triple_lt
#hint_xapp triple_sub
#hint_xapp triple_neq
#hint_xapp triple_arrayFun_length
#hint_xapp triple_harrayFun_get


namespace Lang

#eval tacticScriptRef.set (∅)
#eval tacticScriptRef.get

set_option hsimp.verify false
set_option hsimp.yolo true

set_option Elab.async false



elab "test_mode_init_current_position" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)

--variable (foo1 foo2 foo3 foo4 foo5 foo6 foo7 foo8 foo9 foo10 foo11 foo12 foo13 foo14 foo15 foo16 foo17 foo18 foo19 foo20 foo21 foo22 foo23 foo24 foo25 foo26 foo27 foo28 foo29 foo30 foo31 foo32 foo33 foo34 foo35 foo36 foo37 foo38 foo39 foo40 foo41 foo42 foo43 foo44 foo45 foo46 foo47 foo48 foo49 foo50 foo51 foo52 foo53 foo54 foo55 foo56 foo57 foo58 foo59 foo60 foo61 foo62 foo63 foo64 foo65 foo66 foo67 foo68 foo69 foo70 foo71 foo72 foo73 foo74 foo75 foo76 foo77 foo78 foo79 foo80 foo81 foo82 foo83 foo84 foo85 foo86 foo87 foo88 foo89 foo90 foo91 foo92 foo93 foo94 foo95 foo96 foo97 foo98 foo99 foo100 foo101 foo102 foo103 foo104 foo105 foo106 foo107 foo108 foo109 foo110 foo111 foo112 foo113 foo114 foo115 foo116 foo117 foo118 foo119 foo120 foo121 foo122 foo123 foo124 foo125 foo126 foo127 foo128 foo129 foo130 foo131 foo132 foo133 foo134 foo135 foo136 foo137 foo138 foo139 foo140 foo141 foo142 foo143 foo144 foo145 foo146 foo147 foo148 foo149 foo150 foo151 foo152 foo153 foo154 foo155 foo156 foo157 foo158 foo159 foo160 foo161 foo162 foo163 foo164 foo165 foo166 foo167 foo168 foo169 foo170 foo171 foo172 foo173 foo174 foo175 foo176 foo177 foo178 foo179 foo180 foo181 foo182 foo183 foo184 foo185 foo186 foo187 foo188 foo189 foo190 foo191 foo192 foo193 foo194 foo195 foo196 foo197 foo198 foo199 foo200 foo201 foo202 foo203 foo204 foo205 foo206 foo207 foo208 foo209 foo210 foo211 foo212 foo213 foo214 foo215 foo216 foo217 foo218 foo219 foo220 foo221 foo222 foo223 foo224 foo225 foo226 foo227 foo228 foo229 foo230 foo231 foo232 foo233 foo234 foo235 foo236 foo237 foo238 foo239 foo240 foo241 foo242 foo243 foo244 foo245 foo246 foo247 foo248 foo249 foo250 foo251 foo252 foo253 foo254 foo255 foo256 foo257 foo258 foo259 foo260 foo261 foo262 foo263 foo264 foo265 foo266 foo267 foo268 foo269 foo270 foo271 foo272 foo273 foo274 foo275 foo276 foo277 foo278 foo279 foo280 foo281 foo282 foo283 foo284 foo285 foo286 foo287 foo288 foo289 foo290 foo291 foo292 foo293 foo294 foo295 foo296 foo297 foo298 foo299 foo300 foo301 foo302 foo303 foo304 foo305 foo306 foo307 foo308 foo309 foo310 foo311 foo312 foo313 foo314 foo315 foo316 foo317 foo318 foo319 foo320 foo321 foo322 foo323 foo324 foo325 foo326 foo327 foo328 foo329 foo330 foo331 foo332 foo333 foo334 foo335 foo336 foo337 foo338 foo339 foo340 foo341 foo342 foo343 foo344 foo345 foo346 foo347 foo348 foo349 foo350 foo351 foo352 foo353 foo354 foo355 foo356 foo357 foo358 foo359 foo360 foo361 foo362 foo363 foo364 foo365 foo366 foo367 foo368 foo369 foo370 foo371 foo372 foo373 foo374 foo375 foo376 foo377 foo378 foo379 foo380 foo381 foo382 foo383 foo384 foo385 foo386 foo387 foo388 foo389 foo390 foo391 foo392 foo393 foo394 foo395 foo396 foo397 foo398 foo399 foo400 foo401 foo402 foo403 foo404 foo405 foo406 foo407 foo408 foo409 foo410 foo411 foo412 foo413 foo414 foo415 foo416 foo417 foo418 foo419 foo420 foo421 foo422 foo423 foo424 foo425 foo426 foo427 foo428 foo429 foo430 foo431 foo432 foo433 foo434 foo435 foo436 foo437 foo438 foo439 foo440 foo441 foo442 foo443 foo444 foo445 foo446 foo447 foo448 foo449 foo450 foo451 foo452 foo453 foo454 foo455 foo456 foo457 foo458 foo459 foo460 foo461 foo462 foo463 foo464 foo465 foo466 foo467 foo468 foo469 foo470 foo471 foo472 foo473 foo474 foo475 foo476 foo477 foo478 foo479 foo480 foo481 foo482 foo483 foo484 foo485 foo486 foo487 foo488 foo489 foo490 foo491 foo492 foo493 foo494 foo495 foo496 foo497 foo498 foo499 foo500 foo501 foo502 foo503 foo504 foo505 foo506 foo507 foo508 foo509 foo510 foo511 foo512 foo513 foo514 foo515 foo516 foo517 foo518 foo519 foo520 foo521 foo522 foo523 foo524 foo525 foo526 foo527 foo528 foo529 foo530 foo531 foo532 foo533 foo534 foo535 foo536 foo537 foo538 foo539 foo540 foo541 foo542 foo543 foo544 foo545 foo546 foo547 foo548 foo549 foo550 foo551 foo552 foo553 foo554 foo555 foo556 foo557 foo558 foo559 foo560 foo561 foo562 foo563 foo564 foo565 foo566 foo567 foo568 foo569 foo570 foo571 foo572 foo573 foo574 foo575 foo576 foo577 foo578 foo579 foo580 foo581 foo582 foo583 foo584 foo585 foo586 foo587 foo588 foo589 foo590 foo591 foo592 foo593 foo594 foo595 foo596 foo597 foo598 foo599 foo600 foo601 foo602 foo603 foo604 foo605 foo606 foo607 foo608 foo609 foo610 foo611 foo612 foo613 foo614 foo615 foo616 foo617 foo618 foo619 foo620 foo621 foo622 foo623 foo624 foo625 foo626 foo627 foo628 foo629 foo630 foo631 foo632 foo633 foo634 foo635 foo636 foo637 foo638 foo639 foo640 foo641 foo642 foo643 foo644 foo645 foo646 foo647 foo648 foo649 foo650 foo651 foo652 foo653 foo654 foo655 foo656 foo657 foo658 foo659 foo660 foo661 foo662 foo663 foo664 foo665 foo666 foo667 foo668 foo669 foo670 foo671 foo672 foo673 foo674 foo675 foo676 foo677 foo678 foo679 foo680 foo681 foo682 foo683 foo684 foo685 foo686 foo687 foo688 foo689 foo690 foo691 foo692 foo693 foo694 foo695 foo696 foo697 foo698 foo699 foo700 foo701 foo702 foo703 foo704 foo705 foo706 foo707 foo708 foo709 foo710 foo711 foo712 foo713 foo714 foo715 foo716 foo717 foo718 foo719 foo720 foo721 foo722 foo723 foo724 foo725 foo726 foo727 foo728 foo729 foo730 foo731 foo732 foo733 foo734 foo735 foo736 foo737 foo738 foo739 foo740 foo741 foo742 foo743 foo744 foo745 foo746 foo747 foo748 foo749 foo750 foo751 foo752 foo753 foo754 foo755 foo756 foo757 foo758 foo759 foo760 foo761 foo762 foo763 foo764 foo765 foo766 foo767 foo768 foo769 foo770 foo771 foo772 foo773 foo774 foo775 foo776 foo777 foo778 foo779 foo780 foo781 foo782 foo783 foo784 foo785 foo786 foo787 foo788 foo789 foo790 foo791 foo792 foo793 foo794 foo795 foo796 foo797 foo798 foo799 foo800 foo801 foo802 foo803 foo804 foo805 foo806 foo807 foo808 foo809 foo810 foo811 foo812 foo813 foo814 foo815 foo816 foo817 foo818 foo819 foo820 foo821 foo822 foo823 foo824 foo825 foo826 foo827 foo828 foo829 foo830 foo831 foo832 foo833 foo834 foo835 foo836 foo837 foo838 foo839 foo840 foo841 foo842 foo843 foo844 foo845 foo846 foo847 foo848 foo849 foo850 foo851 foo852 foo853 foo854 foo855 foo856 foo857 foo858 foo859 foo860 foo861 foo862 foo863 foo864 foo865 foo866 foo867 foo868 foo869 foo870 foo871 foo872 foo873 foo874 foo875 foo876 foo877 foo878 foo879 foo880 foo881 foo882 foo883 foo884 foo885 foo886 foo887 foo888 foo889 foo890 foo891 foo892 foo893 foo894 foo895 foo896 foo897 foo898 foo899 foo900: hProp)

set_option maxRecDepth 500000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000
set_option trace.xsimp false
--variable (foo1 foo2 foo3 foo4 foo5 foo6 foo7 foo8 foo9 foo10 foo11 foo12 foo13 foo14 foo15 foo16 foo17 foo18 foo19 foo20 foo21 foo22 foo23 foo24 foo25 foo26 foo27 foo28 foo29 foo30 foo31 foo32 foo33 foo34 foo35 foo36 foo37 foo38 foo39 foo40 foo41 foo42 foo43 foo44 foo45 foo46 foo47 foo48 foo49 foo50 foo51 foo52 foo53 foo54 foo55 foo56 foo57 foo58 foo59 foo60 foo61 foo62 foo63 foo64 foo65 foo66 foo67 foo68 foo69 foo70 foo71 foo72 foo73 foo74 foo75 foo76 foo77 foo78 foo79 foo80 foo81 foo82 foo83 foo84 foo85 foo86 foo87 foo88 foo89 foo90 foo91 foo92 foo93 foo94 foo95 foo96 foo97 foo98 foo99 foo100 foo101 foo102 foo103 foo104 foo105 foo106 foo107 foo108 foo109 foo110 foo111 foo112 foo113 foo114 foo115 foo116 foo117 foo118 foo119 foo120 foo121 foo122 foo123 foo124 foo125 foo126 foo127 foo128 foo129 foo130 foo131 foo132 foo133 foo134 foo135 foo136 foo137 foo138 foo139 foo140 foo141 foo142 foo143 foo144 foo145 foo146 foo147 foo148 foo149 foo150 foo151 foo152 foo153 foo154 foo155 foo156 foo157 foo158 foo159 foo160 foo161 foo162 foo163 foo164 foo165 foo166 foo167 foo168 foo169 foo170 foo171 foo172 foo173 foo174 foo175 foo176 foo177 foo178 foo179 foo180 foo181 foo182 foo183 foo184 foo185 foo186 foo187 foo188 foo189 foo190 foo191 foo192 foo193 foo194 foo195 foo196 foo197 foo198 foo199 foo200 foo201 foo202 foo203 foo204 foo205 foo206 foo207 foo208 foo209 foo210 foo211 foo212 foo213 foo214 foo215 foo216 foo217 foo218 foo219 foo220 foo221 foo222 foo223 foo224 foo225 foo226 foo227 foo228 foo229 foo230 foo231 foo232 foo233 foo234 foo235 foo236 foo237 foo238 foo239 foo240 foo241 foo242 foo243 foo244 foo245 foo246 foo247 foo248 foo249 foo250 foo251 foo252 foo253 foo254 foo255 foo256 foo257 foo258 foo259 foo260 foo261 foo262 foo263 foo264 foo265 foo266 foo267 foo268 foo269 foo270 foo271 foo272 foo273 foo274 foo275 foo276 foo277 foo278 foo279 foo280 foo281 foo282 foo283 foo284 foo285 foo286 foo287 foo288 foo289 foo290 foo291 foo292 foo293 foo294 foo295 foo296 foo297 foo298 foo299 foo300 foo301 foo302 foo303 foo304 foo305 foo306 foo307 foo308 foo309 foo310 foo311 foo312 foo313 foo314 foo315 foo316 foo317 foo318 foo319 foo320 foo321 foo322 foo323 foo324 foo325 foo326 foo327 foo328 foo329 foo330 foo331 foo332 foo333 foo334 foo335 foo336 foo337 foo338 foo339 foo340 foo341 foo342 foo343 foo344 foo345 foo346 foo347 foo348 foo349 foo350 foo351 foo352 foo353 foo354 foo355 foo356 foo357 foo358 foo359 foo360 foo361 foo362 foo363 foo364 foo365 foo366 foo367 foo368 foo369 foo370 foo371 foo372 foo373 foo374 foo375 foo376 foo377 foo378 foo379 foo380 foo381 foo382 foo383 foo384 foo385 foo386 foo387 foo388 foo389 foo390 foo391 foo392 foo393 foo394 foo395 foo396 foo397 foo398 foo399 foo400 foo401 foo402 foo403 foo404 foo405 foo406 foo407 foo408 foo409 foo410 foo411 foo412 foo413 foo414 foo415 foo416 foo417 foo418 foo419 foo420 foo421 foo422 foo423 foo424 foo425 foo426 foo427 foo428 foo429 foo430 foo431 foo432 foo433 foo434 foo435 foo436 foo437 foo438 foo439 foo440 foo441 foo442 foo443 foo444 foo445 foo446 foo447 foo448 foo449 foo450 foo451 foo452 foo453 foo454 foo455 foo456 foo457 foo458 foo459 foo460 foo461 foo462 foo463 foo464 foo465 foo466 foo467 foo468 foo469 foo470 foo471 foo472 foo473 foo474 foo475 foo476 foo477 foo478 foo479 foo480 foo481 foo482 foo483 foo484 foo485 foo486 foo487 foo488 foo489 foo490 foo491 foo492 foo493 foo494 foo495 foo496 foo497 foo498 foo499 foo500 foo501 foo502 foo503 foo504 foo505 foo506 foo507 foo508 foo509 foo510 foo511 foo512 foo513 foo514 foo515 foo516 foo517 foo518 foo519 foo520 foo521 foo522 foo523 foo524 foo525 foo526 foo527 foo528 foo529 foo530 foo531 foo532 foo533 foo534 foo535 foo536 foo537 foo538 foo539 foo540 foo541 foo542 foo543 foo544 foo545 foo546 foo547 foo548 foo549 foo550 foo551 foo552 foo553 foo554 foo555 foo556 foo557 foo558 foo559 foo560 foo561 foo562 foo563 foo564 foo565 foo566 foo567 foo568 foo569 foo570 foo571 foo572 foo573 foo574 foo575 foo576 foo577 foo578 foo579 foo580 foo581 foo582 foo583 foo584 foo585 foo586 foo587 foo588 foo589 foo590 foo591 foo592 foo593 foo594 foo595 foo596 foo597 foo598 foo599 foo600 foo601 foo602 foo603 foo604 foo605 foo606 foo607 foo608 foo609 foo610 foo611 foo612 foo613 foo614 foo615 foo616 foo617 foo618 foo619 foo620 foo621 foo622 foo623 foo624 foo625 foo626 foo627 foo628 foo629 foo630 foo631 foo632 foo633 foo634 foo635 foo636 foo637 foo638 foo639 foo640 foo641 foo642 foo643 foo644 foo645 foo646 foo647 foo648 foo649 foo650 foo651 foo652 foo653 foo654 foo655 foo656 foo657 foo658 foo659 foo660 foo661 foo662 foo663 foo664 foo665 foo666 foo667 foo668 foo669 foo670 foo671 foo672 foo673 foo674 foo675 foo676 foo677 foo678 foo679 foo680 foo681 foo682 foo683 foo684 foo685 foo686 foo687 foo688 foo689 foo690 foo691 foo692 foo693 foo694 foo695 foo696 foo697 foo698 foo699 foo700 foo701 foo702 foo703 foo704 foo705 foo706 foo707 foo708 foo709 foo710 foo711 foo712 foo713 foo714 foo715 foo716 foo717 foo718 foo719 foo720 foo721 foo722 foo723 foo724 foo725 foo726 foo727 foo728 foo729 foo730 foo731 foo732 foo733 foo734 foo735 foo736 foo737 foo738 foo739 foo740 foo741 foo742 foo743 foo744 foo745 foo746 foo747 foo748 foo749 foo750 foo751 foo752 foo753 foo754 foo755 foo756 foo757 foo758 foo759 foo760 foo761 foo762 foo763 foo764 foo765 foo766 foo767 foo768 foo769 foo770 foo771 foo772 foo773 foo774 foo775 foo776 foo777 foo778 foo779 foo780 foo781 foo782 foo783 foo784 foo785 foo786 foo787 foo788 foo789 foo790 foo791 foo792 foo793 foo794 foo795 foo796 foo797 foo798 foo799 foo800 foo801 foo802 foo803 foo804 foo805 foo806 foo807 foo808 foo809 foo810 foo811 foo812 foo813 foo814 foo815 foo816 foo817 foo818 foo819 foo820 foo821 foo822 foo823 foo824 foo825 foo826 foo827 foo828 foo829 foo830 foo831 foo832 foo833 foo834 foo835 foo836 foo837 foo838 foo839 foo840 foo841 foo842 foo843 foo844 foo845 foo846 foo847 foo848 foo849 foo850 foo851 foo852 foo853 foo854 foo855 foo856 foo857 foo858 foo859 foo860 foo861 foo862 foo863 foo864 foo865 foo866 foo867 foo868 foo869 foo870 foo871 foo872 foo873 foo874 foo875 foo876 foo877 foo878 foo879 foo880 foo881 foo882 foo883 foo884 foo885 foo886 foo887 foo888 foo889 foo890 foo891 foo892 foo893 foo894 foo895 foo896 foo897 foo898 foo899 foo900: hProp)
axiom foo1 : hProp
axiom foo2 : hProp
axiom foo3 : hProp
axiom foo4 : hProp
axiom foo5 : hProp
axiom foo6 : hProp
axiom foo7 : hProp
axiom foo8 : hProp
axiom foo9 : hProp
axiom foo10 : hProp
axiom foo11 : hProp
axiom foo12 : hProp
axiom foo13 : hProp
axiom foo14 : hProp
axiom foo15 : hProp
axiom foo16 : hProp
axiom foo17 : hProp
axiom foo18 : hProp
axiom foo19 : hProp
axiom foo20 : hProp
axiom foo21 : hProp
axiom foo22 : hProp
axiom foo23 : hProp
axiom foo24 : hProp
axiom foo25 : hProp
axiom foo26 : hProp
axiom foo27 : hProp
axiom foo28 : hProp
axiom foo29 : hProp
axiom foo30 : hProp
axiom foo31 : hProp
axiom foo32 : hProp
axiom foo33 : hProp
axiom foo34 : hProp
axiom foo35 : hProp
axiom foo36 : hProp
axiom foo37 : hProp
axiom foo38 : hProp
axiom foo39 : hProp
axiom foo40 : hProp
axiom foo41 : hProp
axiom foo42 : hProp
axiom foo43 : hProp
axiom foo44 : hProp
axiom foo45 : hProp
axiom foo46 : hProp
axiom foo47 : hProp
axiom foo48 : hProp
axiom foo49 : hProp
axiom foo50 : hProp
axiom foo51 : hProp
axiom foo52 : hProp
axiom foo53 : hProp
axiom foo54 : hProp
axiom foo55 : hProp
axiom foo56 : hProp
axiom foo57 : hProp
axiom foo58 : hProp
axiom foo59 : hProp
axiom foo60 : hProp
axiom foo61 : hProp
axiom foo62 : hProp
axiom foo63 : hProp
axiom foo64 : hProp
axiom foo65 : hProp
axiom foo66 : hProp
axiom foo67 : hProp
axiom foo68 : hProp
axiom foo69 : hProp
axiom foo70 : hProp
axiom foo71 : hProp
axiom foo72 : hProp
axiom foo73 : hProp
axiom foo74 : hProp
axiom foo75 : hProp
axiom foo76 : hProp
axiom foo77 : hProp
axiom foo78 : hProp
axiom foo79 : hProp
axiom foo80 : hProp
axiom foo81 : hProp
axiom foo82 : hProp
axiom foo83 : hProp
axiom foo84 : hProp
axiom foo85 : hProp
axiom foo86 : hProp
axiom foo87 : hProp
axiom foo88 : hProp
axiom foo89 : hProp
axiom foo90 : hProp
axiom foo91 : hProp
axiom foo92 : hProp
axiom foo93 : hProp
axiom foo94 : hProp
axiom foo95 : hProp
axiom foo96 : hProp
axiom foo97 : hProp
axiom foo98 : hProp
axiom foo99 : hProp
axiom foo100 : hProp
axiom foo101 : hProp
axiom foo102 : hProp
axiom foo103 : hProp
axiom foo104 : hProp
axiom foo105 : hProp
axiom foo106 : hProp
axiom foo107 : hProp
axiom foo108 : hProp
axiom foo109 : hProp
axiom foo110 : hProp
axiom foo111 : hProp
axiom foo112 : hProp
axiom foo113 : hProp
axiom foo114 : hProp
axiom foo115 : hProp
axiom foo116 : hProp
axiom foo117 : hProp
axiom foo118 : hProp
axiom foo119 : hProp
axiom foo120 : hProp
axiom foo121 : hProp
axiom foo122 : hProp
axiom foo123 : hProp
axiom foo124 : hProp
axiom foo125 : hProp
axiom foo126 : hProp
axiom foo127 : hProp
axiom foo128 : hProp
axiom foo129 : hProp
axiom foo130 : hProp
axiom foo131 : hProp
axiom foo132 : hProp
axiom foo133 : hProp
axiom foo134 : hProp
axiom foo135 : hProp
axiom foo136 : hProp
axiom foo137 : hProp
axiom foo138 : hProp
axiom foo139 : hProp
axiom foo140 : hProp
axiom foo141 : hProp
axiom foo142 : hProp
axiom foo143 : hProp
axiom foo144 : hProp
axiom foo145 : hProp
axiom foo146 : hProp
axiom foo147 : hProp
axiom foo148 : hProp
axiom foo149 : hProp
axiom foo150 : hProp
axiom foo151 : hProp
axiom foo152 : hProp
axiom foo153 : hProp
axiom foo154 : hProp
axiom foo155 : hProp
axiom foo156 : hProp
axiom foo157 : hProp
axiom foo158 : hProp
axiom foo159 : hProp
axiom foo160 : hProp
axiom foo161 : hProp
axiom foo162 : hProp
axiom foo163 : hProp
axiom foo164 : hProp
axiom foo165 : hProp
axiom foo166 : hProp
axiom foo167 : hProp
axiom foo168 : hProp
axiom foo169 : hProp
axiom foo170 : hProp
axiom foo171 : hProp
axiom foo172 : hProp
axiom foo173 : hProp
axiom foo174 : hProp
axiom foo175 : hProp
axiom foo176 : hProp
axiom foo177 : hProp
axiom foo178 : hProp
axiom foo179 : hProp
axiom foo180 : hProp
axiom foo181 : hProp
axiom foo182 : hProp
axiom foo183 : hProp
axiom foo184 : hProp
axiom foo185 : hProp
axiom foo186 : hProp
axiom foo187 : hProp
axiom foo188 : hProp
axiom foo189 : hProp
axiom foo190 : hProp
axiom foo191 : hProp
axiom foo192 : hProp
axiom foo193 : hProp
axiom foo194 : hProp
axiom foo195 : hProp
axiom foo196 : hProp
axiom foo197 : hProp
axiom foo198 : hProp
axiom foo199 : hProp
axiom foo200 : hProp
axiom foo201 : hProp
axiom foo202 : hProp
axiom foo203 : hProp
axiom foo204 : hProp
axiom foo205 : hProp
axiom foo206 : hProp
axiom foo207 : hProp
axiom foo208 : hProp
axiom foo209 : hProp
axiom foo210 : hProp
axiom foo211 : hProp
axiom foo212 : hProp
axiom foo213 : hProp
axiom foo214 : hProp
axiom foo215 : hProp
axiom foo216 : hProp
axiom foo217 : hProp
axiom foo218 : hProp
axiom foo219 : hProp
axiom foo220 : hProp
axiom foo221 : hProp
axiom foo222 : hProp
axiom foo223 : hProp
axiom foo224 : hProp
axiom foo225 : hProp
axiom foo226 : hProp
axiom foo227 : hProp
axiom foo228 : hProp
axiom foo229 : hProp
axiom foo230 : hProp
axiom foo231 : hProp
axiom foo232 : hProp
axiom foo233 : hProp
axiom foo234 : hProp
axiom foo235 : hProp
axiom foo236 : hProp
axiom foo237 : hProp
axiom foo238 : hProp
axiom foo239 : hProp
axiom foo240 : hProp
axiom foo241 : hProp
axiom foo242 : hProp
axiom foo243 : hProp
axiom foo244 : hProp
axiom foo245 : hProp
axiom foo246 : hProp
axiom foo247 : hProp
axiom foo248 : hProp
axiom foo249 : hProp
axiom foo250 : hProp
axiom foo251 : hProp
axiom foo252 : hProp
axiom foo253 : hProp
axiom foo254 : hProp
axiom foo255 : hProp
axiom foo256 : hProp
axiom foo257 : hProp
axiom foo258 : hProp
axiom foo259 : hProp
axiom foo260 : hProp
axiom foo261 : hProp
axiom foo262 : hProp
axiom foo263 : hProp
axiom foo264 : hProp
axiom foo265 : hProp
axiom foo266 : hProp
axiom foo267 : hProp
axiom foo268 : hProp
axiom foo269 : hProp
axiom foo270 : hProp
axiom foo271 : hProp
axiom foo272 : hProp
axiom foo273 : hProp
axiom foo274 : hProp
axiom foo275 : hProp
axiom foo276 : hProp
axiom foo277 : hProp
axiom foo278 : hProp
axiom foo279 : hProp
axiom foo280 : hProp
axiom foo281 : hProp
axiom foo282 : hProp
axiom foo283 : hProp
axiom foo284 : hProp
axiom foo285 : hProp
axiom foo286 : hProp
axiom foo287 : hProp
axiom foo288 : hProp
axiom foo289 : hProp
axiom foo290 : hProp
axiom foo291 : hProp
axiom foo292 : hProp
axiom foo293 : hProp
axiom foo294 : hProp
axiom foo295 : hProp
axiom foo296 : hProp
axiom foo297 : hProp
axiom foo298 : hProp
axiom foo299 : hProp
axiom foo300 : hProp
axiom foo301 : hProp
axiom foo302 : hProp
axiom foo303 : hProp
axiom foo304 : hProp
axiom foo305 : hProp
axiom foo306 : hProp
axiom foo307 : hProp
axiom foo308 : hProp
axiom foo309 : hProp
axiom foo310 : hProp
axiom foo311 : hProp
axiom foo312 : hProp
axiom foo313 : hProp
axiom foo314 : hProp
axiom foo315 : hProp
axiom foo316 : hProp
axiom foo317 : hProp
axiom foo318 : hProp
axiom foo319 : hProp
axiom foo320 : hProp
axiom foo321 : hProp
axiom foo322 : hProp
axiom foo323 : hProp
axiom foo324 : hProp
axiom foo325 : hProp
axiom foo326 : hProp
axiom foo327 : hProp
axiom foo328 : hProp
axiom foo329 : hProp
axiom foo330 : hProp
axiom foo331 : hProp
axiom foo332 : hProp
axiom foo333 : hProp
axiom foo334 : hProp
axiom foo335 : hProp
axiom foo336 : hProp
axiom foo337 : hProp
axiom foo338 : hProp
axiom foo339 : hProp
axiom foo340 : hProp
axiom foo341 : hProp
axiom foo342 : hProp
axiom foo343 : hProp
axiom foo344 : hProp
axiom foo345 : hProp
axiom foo346 : hProp
axiom foo347 : hProp
axiom foo348 : hProp
axiom foo349 : hProp
axiom foo350 : hProp
axiom foo351 : hProp
axiom foo352 : hProp
axiom foo353 : hProp
axiom foo354 : hProp
axiom foo355 : hProp
axiom foo356 : hProp
axiom foo357 : hProp
axiom foo358 : hProp
axiom foo359 : hProp
axiom foo360 : hProp
axiom foo361 : hProp
axiom foo362 : hProp
axiom foo363 : hProp
axiom foo364 : hProp
axiom foo365 : hProp
axiom foo366 : hProp
axiom foo367 : hProp
axiom foo368 : hProp
axiom foo369 : hProp
axiom foo370 : hProp
axiom foo371 : hProp
axiom foo372 : hProp
axiom foo373 : hProp
axiom foo374 : hProp
axiom foo375 : hProp
axiom foo376 : hProp
axiom foo377 : hProp
axiom foo378 : hProp
axiom foo379 : hProp
axiom foo380 : hProp
axiom foo381 : hProp
axiom foo382 : hProp
axiom foo383 : hProp
axiom foo384 : hProp
axiom foo385 : hProp
axiom foo386 : hProp
axiom foo387 : hProp
axiom foo388 : hProp
axiom foo389 : hProp
axiom foo390 : hProp
axiom foo391 : hProp
axiom foo392 : hProp
axiom foo393 : hProp
axiom foo394 : hProp
axiom foo395 : hProp
axiom foo396 : hProp
axiom foo397 : hProp
axiom foo398 : hProp
axiom foo399 : hProp
axiom foo400 : hProp
axiom foo401 : hProp
axiom foo402 : hProp
axiom foo403 : hProp
axiom foo404 : hProp
axiom foo405 : hProp
axiom foo406 : hProp
axiom foo407 : hProp
axiom foo408 : hProp
axiom foo409 : hProp
axiom foo410 : hProp
axiom foo411 : hProp
axiom foo412 : hProp
axiom foo413 : hProp
axiom foo414 : hProp
axiom foo415 : hProp
axiom foo416 : hProp
axiom foo417 : hProp
axiom foo418 : hProp
axiom foo419 : hProp
axiom foo420 : hProp
axiom foo421 : hProp
axiom foo422 : hProp
axiom foo423 : hProp
axiom foo424 : hProp
axiom foo425 : hProp
axiom foo426 : hProp
axiom foo427 : hProp
axiom foo428 : hProp
axiom foo429 : hProp
axiom foo430 : hProp
axiom foo431 : hProp
axiom foo432 : hProp
axiom foo433 : hProp
axiom foo434 : hProp
axiom foo435 : hProp
axiom foo436 : hProp
axiom foo437 : hProp
axiom foo438 : hProp
axiom foo439 : hProp
axiom foo440 : hProp
axiom foo441 : hProp
axiom foo442 : hProp
axiom foo443 : hProp
axiom foo444 : hProp
axiom foo445 : hProp
axiom foo446 : hProp
axiom foo447 : hProp
axiom foo448 : hProp
axiom foo449 : hProp
axiom foo450 : hProp
axiom foo451 : hProp
axiom foo452 : hProp
axiom foo453 : hProp
axiom foo454 : hProp
axiom foo455 : hProp
axiom foo456 : hProp
axiom foo457 : hProp
axiom foo458 : hProp
axiom foo459 : hProp
axiom foo460 : hProp
axiom foo461 : hProp
axiom foo462 : hProp
axiom foo463 : hProp
axiom foo464 : hProp
axiom foo465 : hProp
axiom foo466 : hProp
axiom foo467 : hProp
axiom foo468 : hProp
axiom foo469 : hProp
axiom foo470 : hProp
axiom foo471 : hProp
axiom foo472 : hProp
axiom foo473 : hProp
axiom foo474 : hProp
axiom foo475 : hProp
axiom foo476 : hProp
axiom foo477 : hProp
axiom foo478 : hProp
axiom foo479 : hProp
axiom foo480 : hProp
axiom foo481 : hProp
axiom foo482 : hProp
axiom foo483 : hProp
axiom foo484 : hProp
axiom foo485 : hProp
axiom foo486 : hProp
axiom foo487 : hProp
axiom foo488 : hProp
axiom foo489 : hProp
axiom foo490 : hProp
axiom foo491 : hProp
axiom foo492 : hProp
axiom foo493 : hProp
axiom foo494 : hProp
axiom foo495 : hProp
axiom foo496 : hProp
axiom foo497 : hProp
axiom foo498 : hProp
axiom foo499 : hProp
axiom foo500 : hProp
axiom foo501 : hProp
axiom foo502 : hProp
axiom foo503 : hProp
axiom foo504 : hProp
axiom foo505 : hProp
axiom foo506 : hProp
axiom foo507 : hProp
axiom foo508 : hProp
axiom foo509 : hProp
axiom foo510 : hProp
axiom foo511 : hProp
axiom foo512 : hProp
axiom foo513 : hProp
axiom foo514 : hProp
axiom foo515 : hProp
axiom foo516 : hProp
axiom foo517 : hProp
axiom foo518 : hProp
axiom foo519 : hProp
axiom foo520 : hProp
axiom foo521 : hProp
axiom foo522 : hProp
axiom foo523 : hProp
axiom foo524 : hProp
axiom foo525 : hProp
axiom foo526 : hProp
axiom foo527 : hProp
axiom foo528 : hProp
axiom foo529 : hProp
axiom foo530 : hProp
axiom foo531 : hProp
axiom foo532 : hProp
axiom foo533 : hProp
axiom foo534 : hProp
axiom foo535 : hProp
axiom foo536 : hProp
axiom foo537 : hProp
axiom foo538 : hProp
axiom foo539 : hProp
axiom foo540 : hProp
axiom foo541 : hProp
axiom foo542 : hProp
axiom foo543 : hProp
axiom foo544 : hProp
axiom foo545 : hProp
axiom foo546 : hProp
axiom foo547 : hProp
axiom foo548 : hProp
axiom foo549 : hProp
axiom foo550 : hProp
axiom foo551 : hProp
axiom foo552 : hProp
axiom foo553 : hProp
axiom foo554 : hProp
axiom foo555 : hProp
axiom foo556 : hProp
axiom foo557 : hProp
axiom foo558 : hProp
axiom foo559 : hProp
axiom foo560 : hProp
axiom foo561 : hProp
axiom foo562 : hProp
axiom foo563 : hProp
axiom foo564 : hProp
axiom foo565 : hProp
axiom foo566 : hProp
axiom foo567 : hProp
axiom foo568 : hProp
axiom foo569 : hProp
axiom foo570 : hProp
axiom foo571 : hProp
axiom foo572 : hProp
axiom foo573 : hProp
axiom foo574 : hProp
axiom foo575 : hProp
axiom foo576 : hProp
axiom foo577 : hProp
axiom foo578 : hProp
axiom foo579 : hProp
axiom foo580 : hProp
axiom foo581 : hProp
axiom foo582 : hProp
axiom foo583 : hProp
axiom foo584 : hProp
axiom foo585 : hProp
axiom foo586 : hProp
axiom foo587 : hProp
axiom foo588 : hProp
axiom foo589 : hProp
axiom foo590 : hProp
axiom foo591 : hProp
axiom foo592 : hProp
axiom foo593 : hProp
axiom foo594 : hProp
axiom foo595 : hProp
axiom foo596 : hProp
axiom foo597 : hProp
axiom foo598 : hProp
axiom foo599 : hProp
axiom foo600 : hProp
axiom foo601 : hProp
axiom foo602 : hProp
axiom foo603 : hProp
axiom foo604 : hProp
axiom foo605 : hProp
axiom foo606 : hProp
axiom foo607 : hProp
axiom foo608 : hProp
axiom foo609 : hProp
axiom foo610 : hProp
axiom foo611 : hProp
axiom foo612 : hProp
axiom foo613 : hProp
axiom foo614 : hProp
axiom foo615 : hProp
axiom foo616 : hProp
axiom foo617 : hProp
axiom foo618 : hProp
axiom foo619 : hProp
axiom foo620 : hProp
axiom foo621 : hProp
axiom foo622 : hProp
axiom foo623 : hProp
axiom foo624 : hProp
axiom foo625 : hProp
axiom foo626 : hProp
axiom foo627 : hProp
axiom foo628 : hProp
axiom foo629 : hProp
axiom foo630 : hProp
axiom foo631 : hProp
axiom foo632 : hProp
axiom foo633 : hProp
axiom foo634 : hProp
axiom foo635 : hProp
axiom foo636 : hProp
axiom foo637 : hProp
axiom foo638 : hProp
axiom foo639 : hProp
axiom foo640 : hProp
axiom foo641 : hProp
axiom foo642 : hProp
axiom foo643 : hProp
axiom foo644 : hProp
axiom foo645 : hProp
axiom foo646 : hProp
axiom foo647 : hProp
axiom foo648 : hProp
axiom foo649 : hProp
axiom foo650 : hProp
axiom foo651 : hProp
axiom foo652 : hProp
axiom foo653 : hProp
axiom foo654 : hProp
axiom foo655 : hProp
axiom foo656 : hProp
axiom foo657 : hProp
axiom foo658 : hProp
axiom foo659 : hProp
axiom foo660 : hProp
axiom foo661 : hProp
axiom foo662 : hProp
axiom foo663 : hProp
axiom foo664 : hProp
axiom foo665 : hProp
axiom foo666 : hProp
axiom foo667 : hProp
axiom foo668 : hProp
axiom foo669 : hProp
axiom foo670 : hProp
axiom foo671 : hProp
axiom foo672 : hProp
axiom foo673 : hProp
axiom foo674 : hProp
axiom foo675 : hProp
axiom foo676 : hProp
axiom foo677 : hProp
axiom foo678 : hProp
axiom foo679 : hProp
axiom foo680 : hProp
axiom foo681 : hProp
axiom foo682 : hProp
axiom foo683 : hProp
axiom foo684 : hProp
axiom foo685 : hProp
axiom foo686 : hProp
axiom foo687 : hProp
axiom foo688 : hProp
axiom foo689 : hProp
axiom foo690 : hProp
axiom foo691 : hProp
axiom foo692 : hProp
axiom foo693 : hProp
axiom foo694 : hProp
axiom foo695 : hProp
axiom foo696 : hProp
axiom foo697 : hProp
axiom foo698 : hProp
axiom foo699 : hProp
axiom foo700 : hProp
axiom foo701 : hProp
axiom foo702 : hProp
axiom foo703 : hProp
axiom foo704 : hProp
axiom foo705 : hProp
axiom foo706 : hProp
axiom foo707 : hProp
axiom foo708 : hProp
axiom foo709 : hProp
axiom foo710 : hProp
axiom foo711 : hProp
axiom foo712 : hProp
axiom foo713 : hProp
axiom foo714 : hProp
axiom foo715 : hProp
axiom foo716 : hProp
axiom foo717 : hProp
axiom foo718 : hProp
axiom foo719 : hProp
axiom foo720 : hProp
axiom foo721 : hProp
axiom foo722 : hProp
axiom foo723 : hProp
axiom foo724 : hProp
axiom foo725 : hProp
axiom foo726 : hProp
axiom foo727 : hProp
axiom foo728 : hProp
axiom foo729 : hProp
axiom foo730 : hProp
axiom foo731 : hProp
axiom foo732 : hProp
axiom foo733 : hProp
axiom foo734 : hProp
axiom foo735 : hProp
axiom foo736 : hProp
axiom foo737 : hProp
axiom foo738 : hProp
axiom foo739 : hProp
axiom foo740 : hProp
axiom foo741 : hProp
axiom foo742 : hProp
axiom foo743 : hProp
axiom foo744 : hProp
axiom foo745 : hProp
axiom foo746 : hProp
axiom foo747 : hProp
axiom foo748 : hProp
axiom foo749 : hProp
axiom foo750 : hProp
axiom foo751 : hProp
axiom foo752 : hProp
axiom foo753 : hProp
axiom foo754 : hProp
axiom foo755 : hProp
axiom foo756 : hProp
axiom foo757 : hProp
axiom foo758 : hProp
axiom foo759 : hProp
axiom foo760 : hProp
axiom foo761 : hProp
axiom foo762 : hProp
axiom foo763 : hProp
axiom foo764 : hProp
axiom foo765 : hProp
axiom foo766 : hProp
axiom foo767 : hProp
axiom foo768 : hProp
axiom foo769 : hProp
axiom foo770 : hProp
axiom foo771 : hProp
axiom foo772 : hProp
axiom foo773 : hProp
axiom foo774 : hProp
axiom foo775 : hProp
axiom foo776 : hProp
axiom foo777 : hProp
axiom foo778 : hProp
axiom foo779 : hProp
axiom foo780 : hProp
axiom foo781 : hProp
axiom foo782 : hProp
axiom foo783 : hProp
axiom foo784 : hProp
axiom foo785 : hProp
axiom foo786 : hProp
axiom foo787 : hProp
axiom foo788 : hProp
axiom foo789 : hProp
axiom foo790 : hProp
axiom foo791 : hProp
axiom foo792 : hProp
axiom foo793 : hProp
axiom foo794 : hProp
axiom foo795 : hProp
axiom foo796 : hProp
axiom foo797 : hProp
axiom foo798 : hProp
axiom foo799 : hProp
axiom foo800 : hProp
axiom foo801 : hProp
axiom foo802 : hProp
axiom foo803 : hProp
axiom foo804 : hProp
axiom foo805 : hProp
axiom foo806 : hProp
axiom foo807 : hProp
axiom foo808 : hProp
axiom foo809 : hProp
axiom foo810 : hProp
axiom foo811 : hProp
axiom foo812 : hProp
axiom foo813 : hProp
axiom foo814 : hProp
axiom foo815 : hProp
axiom foo816 : hProp
axiom foo817 : hProp
axiom foo818 : hProp
axiom foo819 : hProp
axiom foo820 : hProp
axiom foo821 : hProp
axiom foo822 : hProp
axiom foo823 : hProp
axiom foo824 : hProp
axiom foo825 : hProp
axiom foo826 : hProp
axiom foo827 : hProp
axiom foo828 : hProp
axiom foo829 : hProp
axiom foo830 : hProp
axiom foo831 : hProp
axiom foo832 : hProp
axiom foo833 : hProp
axiom foo834 : hProp
axiom foo835 : hProp
axiom foo836 : hProp
axiom foo837 : hProp
axiom foo838 : hProp
axiom foo839 : hProp
axiom foo840 : hProp
axiom foo841 : hProp
axiom foo842 : hProp
axiom foo843 : hProp
axiom foo844 : hProp
axiom foo845 : hProp
axiom foo846 : hProp
axiom foo847 : hProp
axiom foo848 : hProp
axiom foo849 : hProp
axiom foo850 : hProp
axiom foo851 : hProp
axiom foo852 : hProp
axiom foo853 : hProp
axiom foo854 : hProp
axiom foo855 : hProp
axiom foo856 : hProp
axiom foo857 : hProp
axiom foo858 : hProp
axiom foo859 : hProp
axiom foo860 : hProp
axiom foo861 : hProp
axiom foo862 : hProp
axiom foo863 : hProp
axiom foo864 : hProp
axiom foo865 : hProp
axiom foo866 : hProp
axiom foo867 : hProp
axiom foo868 : hProp
axiom foo869 : hProp
axiom foo870 : hProp
axiom foo871 : hProp
axiom foo872 : hProp
axiom foo873 : hProp
axiom foo874 : hProp
axiom foo875 : hProp
axiom foo876 : hProp
axiom foo877 : hProp
axiom foo878 : hProp
axiom foo879 : hProp
axiom foo880 : hProp
axiom foo881 : hProp
axiom foo882 : hProp
axiom foo883 : hProp
axiom foo884 : hProp
axiom foo885 : hProp
axiom foo886 : hProp
axiom foo887 : hProp
axiom foo888 : hProp
axiom foo889 : hProp
axiom foo890 : hProp
axiom foo891 : hProp
axiom foo892 : hProp
axiom foo893 : hProp
axiom foo894 : hProp
axiom foo895 : hProp
axiom foo896 : hProp
axiom foo897 : hProp
axiom foo898 : hProp
axiom foo899 : hProp
axiom foo900 : hProp
axiom foo901 : hProp
axiom foo902 : hProp
axiom foo903 : hProp
axiom foo904 : hProp
axiom foo905 : hProp
axiom foo906 : hProp
axiom foo907 : hProp
axiom foo908 : hProp
axiom foo909 : hProp
axiom foo910 : hProp
axiom foo911 : hProp
axiom foo912 : hProp
axiom foo913 : hProp
axiom foo914 : hProp
axiom foo915 : hProp
axiom foo916 : hProp
axiom foo917 : hProp
axiom foo918 : hProp
axiom foo919 : hProp
axiom foo920 : hProp
axiom foo921 : hProp
axiom foo922 : hProp
axiom foo923 : hProp
axiom foo924 : hProp
axiom foo925 : hProp
axiom foo926 : hProp
axiom foo927 : hProp
axiom foo928 : hProp
axiom foo929 : hProp
axiom foo930 : hProp
axiom foo931 : hProp
axiom foo932 : hProp
axiom foo933 : hProp
axiom foo934 : hProp
axiom foo935 : hProp
axiom foo936 : hProp
axiom foo937 : hProp
axiom foo938 : hProp
axiom foo939 : hProp
axiom foo940 : hProp
axiom foo941 : hProp
axiom foo942 : hProp
axiom foo943 : hProp
axiom foo944 : hProp
axiom foo945 : hProp
axiom foo946 : hProp
axiom foo947 : hProp
axiom foo948 : hProp
axiom foo949 : hProp
axiom foo950 : hProp
axiom foo951 : hProp
axiom foo952 : hProp
axiom foo953 : hProp
axiom foo954 : hProp
axiom foo955 : hProp
axiom foo956 : hProp
axiom foo957 : hProp
axiom foo958 : hProp
axiom foo959 : hProp
axiom foo960 : hProp
axiom foo961 : hProp
axiom foo962 : hProp
axiom foo963 : hProp
axiom foo964 : hProp
axiom foo965 : hProp
axiom foo966 : hProp
axiom foo967 : hProp
axiom foo968 : hProp
axiom foo969 : hProp
axiom foo970 : hProp
axiom foo971 : hProp
axiom foo972 : hProp
axiom foo973 : hProp
axiom foo974 : hProp
axiom foo975 : hProp
axiom foo976 : hProp
axiom foo977 : hProp
axiom foo978 : hProp
axiom foo979 : hProp
axiom foo980 : hProp
axiom foo981 : hProp
axiom foo982 : hProp
axiom foo983 : hProp
axiom foo984 : hProp
axiom foo985 : hProp
axiom foo986 : hProp
axiom foo987 : hProp
axiom foo988 : hProp
axiom foo989 : hProp
axiom foo990 : hProp
axiom foo991 : hProp
axiom foo992 : hProp
axiom foo993 : hProp
axiom foo994 : hProp
axiom foo995 : hProp
axiom foo996 : hProp
axiom foo997 : hProp
axiom foo998 : hProp
axiom foo999 : hProp
axiom foo1000 : hProp

abbrev lhs : hProp :=    foo161 ∗ foo348 ∗ foo249 ∗ foo505 ∗ foo379 ∗ foo978 ∗ foo251 ∗ foo525 ∗ foo264 ∗ foo370 ∗
  foo968 ∗ foo64 ∗ foo809 ∗ foo909 ∗ foo3 ∗ foo395 ∗ foo34 ∗ foo290 ∗ foo126 ∗ foo424 ∗
  foo594 ∗ foo681 ∗ foo934 ∗ foo859 ∗ foo357 ∗ foo225 ∗ foo566 ∗ foo137 ∗ foo541 ∗ foo420 ∗
  foo758 ∗ foo206 ∗ foo322 ∗ foo562 ∗ foo152 ∗ foo208 ∗ foo139 ∗ foo738 ∗ foo743 ∗ foo415 ∗
  foo975 ∗ foo17 ∗ foo338 ∗ foo246 ∗ foo103 ∗ foo334 ∗ foo218 ∗ foo437 ∗ foo689 ∗ foo780 ∗
  foo236 ∗ foo12 ∗ foo990 ∗ foo100 ∗ foo527 ∗ foo220 ∗ foo501 ∗ foo995 ∗ foo685 ∗ foo463 ∗
  foo872 ∗ foo577 ∗ foo664 ∗ foo649 ∗ foo441 ∗ foo546 ∗ foo910 ∗ foo259 ∗ foo410 ∗ foo306 ∗
  foo481 ∗ foo846 ∗ foo898 ∗ foo85 ∗ foo54 ∗ foo482 ∗ foo866 ∗ foo606 ∗ foo770 ∗ foo531 ∗
  foo894 ∗ foo876 ∗ foo507 ∗ foo795 ∗ foo195 ∗ foo202 ∗ foo791 ∗ foo473 ∗ foo805 ∗ foo204 ∗
  foo582 ∗ foo9 ∗ foo474 ∗ foo520 ∗ foo869 ∗ foo245 ∗ foo386 ∗ foo658 ∗ foo494 ∗ foo257 ∗
  foo166 ∗ foo793 ∗ foo528 ∗ foo662 ∗ foo773 ∗ foo346 ∗ foo262 ∗ foo385 ∗ foo365 ∗ foo595 ∗
  foo417 ∗ foo291 ∗ foo824 ∗ foo41 ∗ foo860 ∗ foo27 ∗ foo129 ∗ foo680 ∗ foo1000 ∗ foo987 ∗
  foo109 ∗ foo506 ∗ foo455 ∗ foo535 ∗ foo744 ∗ foo611 ∗ foo724 ∗ foo560 ∗ foo214 ∗ foo797 ∗
  foo283 ∗ foo445 ∗ foo732 ∗ foo280 ∗ foo526 ∗ foo120 ∗ foo38 ∗ foo106 ∗ foo887 ∗ foo647 ∗
  foo43 ∗ foo33 ∗ foo242 ∗ foo300 ∗ foo438 ∗ foo183 ∗ foo621 ∗ foo285 ∗ foo403 ∗ foo999 ∗
  foo331 ∗ foo962 ∗ foo389 ∗ foo715 ∗ foo359 ∗ foo515 ∗ foo796 ∗ foo799 ∗ foo347 ∗ foo867 ∗
  foo156 ∗ foo706 ∗ foo622 ∗ foo524 ∗ foo314 ∗ foo557 ∗ foo194 ∗ foo15 ∗ foo148 ∗ foo740 ∗
  foo20 ∗ foo739 ∗ foo447 ∗ foo589 ∗ foo568 ∗ foo888 ∗ foo825 ∗ foo737 ∗ foo651 ∗ foo173 ∗
  foo952 ∗ foo321 ∗ foo635 ∗ foo446 ∗ foo842 ∗ foo961 ∗ foo603 ∗ foo913 ∗ foo241 ∗ foo847 ∗
  foo140 ∗ foo53 ∗ foo633 ∗ foo586 ∗ foo988 ∗ foo882 ∗ foo431 ∗ foo705 ∗ foo147 ∗ foo951 ∗
  foo723 ∗ foo426 ∗ foo971 ∗ foo720 ∗ foo276 ∗ foo638 ∗ foo432 ∗ foo393 ∗ foo303 ∗ foo850 ∗
  foo452 ∗ foo599 ∗ foo757 ∗ foo644 ∗ foo985 ∗ foo750 ∗ foo323 ∗ foo675 ∗ foo329 ∗ foo950 ∗
  foo570 ∗ foo217 ∗ foo745 ∗ foo377 ∗ foo30 ∗ foo115 ∗ foo23 ∗ foo794 ∗ foo958 ∗ foo517 ∗
  foo966 ∗ foo551 ∗ foo879 ∗ foo190 ∗ foo956 ∗ foo274 ∗ foo776 ∗ foo774 ∗ foo787 ∗ foo235 ∗
  foo897 ∗ foo554 ∗ foo182 ∗ foo21 ∗ foo392 ∗ foo733 ∗ foo113 ∗ foo602 ∗ foo69 ∗ foo25 ∗
  foo974 ∗ foo759 ∗ foo766 ∗ foo687 ∗ foo45 ∗ foo917 ∗ foo630 ∗ foo858 ∗ foo977 ∗ foo661 ∗
  foo169 ∗ foo384 ∗ foo175 ∗ foo883 ∗ foo207 ∗ foo480 ∗ foo450 ∗ foo488 ∗ foo178 ∗ foo912 ∗
  foo66 ∗ foo932 ∗ foo703 ∗ foo731 ∗ foo14 ∗ foo157 ∗ foo716 ∗ foo356 ∗ foo578 ∗ foo617 ∗
  foo117 ∗ foo753 ∗ foo726 ∗ foo626 ∗ foo828 ∗ foo292 ∗ foo454 ∗ foo288 ∗ foo688 ∗ foo203 ∗
  foo434 ∗ foo579 ∗ foo832 ∗ foo671 ∗ foo165 ∗ foo418 ∗ foo532 ∗ foo810 ∗ foo718 ∗ foo874 ∗
  foo383 ∗ foo168 ∗ foo436 ∗ foo965 ∗ foo811 ∗ foo297 ∗ foo282 ∗ foo891 ∗ foo896 ∗ foo221 ∗
  foo263 ∗ foo742 ∗ foo853 ∗ foo769 ∗ foo425 ∗ foo307 ∗ foo360 ∗ foo822 ∗ foo719 ∗ foo326 ∗
  foo666 ∗ foo205 ∗ foo607 ∗ foo293 ∗ foo922 ∗ foo253 ∗ foo701 ∗ foo469 ∗ foo460 ∗ foo188 ∗
  foo399 ∗ foo170 ∗ foo56 ∗ foo614 ∗ foo613 ∗ foo179 ∗ foo901 ∗ foo84 ∗ foo783 ∗ foo372 ∗
  foo18 ∗ foo641 ∗ foo476 ∗ foo693 ∗ foo583 ∗ foo915 ∗ foo584 ∗ foo730 ∗ foo982 ∗ foo939 ∗
  foo673 ∗ foo428 ∗ foo767 ∗ foo342 ∗ foo902 ∗ foo500 ∗ foo650 ∗ foo119 ∗ foo886 ∗ foo765 ∗
  foo518 ∗ foo775 ∗ foo442 ∗ foo711 ∗ foo335 ∗ foo800 ∗ foo32 ∗ foo700 ∗ foo600 ∗ foo905 ∗
  foo864 ∗ foo401 ∗ foo547 ∗ foo224 ∗ foo132 ∗ foo368 ∗ foo653 ∗ foo964 ∗ foo198 ∗ foo471 ∗
  foo550 ∗ foo301 ∗ foo302 ∗ foo108 ∗ foo177 ∗ foo73 ∗ foo677 ∗ foo238 ∗ foo153 ∗ foo11 ∗
  foo994 ∗ foo397 ∗ foo967 ∗ foo124 ∗ foo534 ∗ foo955 ∗ foo713 ∗ foo878 ∗ foo826 ∗ foo620 ∗
  foo865 ∗ foo255 ∗ foo256 ∗ foo914 ∗ foo378 ∗ foo88 ∗ foo545 ∗ foo374 ∗ foo807 ∗ foo943 ∗
  foo654 ∗ foo47 ∗ foo197 ∗ foo699 ∗ foo944 ∗ foo571 ∗ foo400 ∗ foo77 ∗ foo553 ∗ foo76 ∗
  foo439 ∗ foo254 ∗ foo712 ∗ foo116 ∗ foo464 ∗ foo243 ∗ foo567 ∗ foo228 ∗ foo272 ∗ foo189 ∗
  foo319 ∗ foo604 ∗ foo90 ∗ foo470 ∗ foo294 ∗ foo929 ∗ foo857 ∗ foo608 ∗ foo362 ∗ foo134 ∗
  foo324 ∗ foo5 ∗ foo429 ∗ foo278 ∗ foo798 ∗ foo779 ∗ foo829 ∗ foo519 ∗ foo629 ∗ foo522 ∗
  foo155 ∗ foo462 ∗ foo529 ∗ foo957 ∗ foo355 ∗ foo682 ∗ foo489 ∗ foo55 ∗ foo435 ∗ foo234 ∗
  foo855 ∗ foo490 ∗ foo735 ∗ foo856 ∗ foo144 ∗ foo587 ∗ foo167 ∗ foo640 ∗ foo960 ∗ foo548 ∗
  foo133 ∗ foo707 ∗ foo343 ∗ foo823 ∗ foo509 ∗ foo893 ∗ foo118 ∗ foo388 ∗ foo983 ∗ foo382 ∗
  foo833 ∗ foo404 ∗ foo837 ∗ foo229 ∗ foo552 ∗ foo781 ∗ foo804 ∗ foo854 ∗ foo4 ∗ foo87 ∗
  foo63 ∗ foo624 ∗ foo674 ∗ foo28 ∗ foo631 ∗ foo373 ∗ foo808 ∗ foo149 ∗ foo171 ∗ foo986 ∗
  foo375 ∗ foo911 ∗ foo114 ∗ foo366 ∗ foo884 ∗ foo927 ∗ foo305 ∗ foo60 ∗ foo754 ∗ foo628 ∗
  foo698 ∗ foo226 ∗ foo123 ∗ foo935 ∗ foo953 ∗ foo406 ∗ foo862 ∗ foo972 ∗ foo616 ∗ foo340 ∗
  foo709 ∗ foo381 ∗ foo834 ∗ foo349 ∗ foo193 ∗ foo477 ∗ foo402 ∗ foo976 ∗ foo806 ∗ foo248 ∗
  foo863 ∗ foo42 ∗ foo341 ∗ foo768 ∗ foo881 ∗ foo792 ∗ foo449 ∗ foo13 ∗ foo947 ∗ foo643 ∗
  foo513 ∗ foo573 ∗ foo295 ∗ foo409 ∗ foo543 ∗ foo667 ∗ foo260 ∗ foo510 ∗ foo821 ∗ foo354 ∗
  foo946 ∗ foo831 ∗ foo192 ∗ foo127 ∗ foo493 ∗ foo668 ∗ foo299 ∗ foo852 ∗ foo333 ∗ foo461 ∗
  foo412 ∗ foo71 ∗ foo660 ∗ foo678 ∗ foo634 ∗ foo817 ∗ foo128 ∗ foo948 ∗ foo422 ∗ foo523 ∗
  foo923 ∗ foo755 ∗ foo361 ∗ foo925 ∗ foo309 ∗ foo969 ∗ foo941 ∗ foo537 ∗ foo803 ∗ foo423 ∗
  foo993 ∗ foo646 ∗ foo212 ∗ foo313 ∗ foo414 ∗ foo468 ∗ foo727 ∗ foo233 ∗ foo954 ∗ foo670 ∗
  foo569 ∗ foo146 ∗ foo973 ∗ foo351 ∗ foo158 ∗ foo593 ∗ foo762 ∗ foo284 ∗ foo928 ∗ foo572 ∗
  foo849 ∗ foo544 ∗ foo605 ∗ foo610 ∗ foo581 ∗ foo623 ∗ foo875 ∗ foo801 ∗ foo352 ∗ foo933 ∗
  foo657 ∗ foo200 ∗ foo50 ∗ foo908 ∗ foo921 ∗ foo466 ∗ foo390 ∗ foo216 ∗ foo211 ∗ foo344 ∗
  foo485 ∗ foo746 ∗ foo358 ∗ foo31 ∗ foo989 ∗ foo394 ∗ foo213 ∗ foo516 ∗ foo61 ∗ foo237 ∗
  foo92 ∗ foo663 ∗ foo949 ∗ foo448 ∗ foo2 ∗ foo65 ∗ foo530 ∗ foo191 ∗ foo430 ∗ foo408 ∗
  foo180 ∗ foo46 ∗ foo209 ∗ foo936 ∗ foo222 ∗ foo411 ∗ foo427 ∗ foo725 ∗ foo841 ∗ foo596 ∗
  foo101 ∗ foo80 ∗ foo830 ∗ foo615 ∗ foo145 ∗ foo391 ∗ foo868 ∗ foo70 ∗ foo59 ∗ foo94 ∗
  foo7 ∗ foo945 ∗ foo270 ∗ foo843 ∗ foo143 ∗ foo81 ∗ foo907 ∗ foo903 ∗ foo942 ∗ foo478 ∗
  foo57 ∗ foo728 ∗ foo244 ∗ foo328 ∗ foo575 ∗ foo484 ∗ foo475 ∗ foo371 ∗ foo786 ∗ foo710 ∗
  foo885 ∗ foo697 ∗ foo782 ∗ foo150 ∗ foo26 ∗ foo339 ∗ foo981 ∗ foo870 ∗ foo231 ∗ foo906 ∗
  foo695 ∗ foo645 ∗ foo268 ∗ foo51 ∗ foo747 ∗ foo151 ∗ foo597 ∗ foo62 ∗ foo749 ∗ foo277 ∗
  foo330 ∗ foo991 ∗ foo815 ∗ foo279 ∗ foo273 ∗ foo298 ∗ foo1 ∗ foo52 ∗ foo317 ∗ foo172 ∗
  foo22 ∗ foo845 ∗ foo6 ∗ foo538 ∗ foo789 ∗ foo588 ∗ foo304 ∗ foo788 ∗ foo714 ∗ foo920 ∗
  foo835 ∗ foo722 ∗ foo453 ∗ foo141 ∗ foo467 ∗ foo679 ∗ foo312 ∗ foo363 ∗ foo598 ∗ foo761
  def lhs1 : hProp := foo99 ∗ foo380 ∗ foo162 ∗ foo310 ∗ foo44 ∗ foo676 ∗ foo142 ∗ foo514 ∗ foo813 ∗ foo694 ∗
  foo926 ∗ foo756 ∗ foo959 ∗ foo486 ∗ foo281 ∗ foo252 ∗ foo258 ∗ foo591 ∗ foo919 ∗ foo367 ∗
  foo851 ∗ foo239 ∗ foo899 ∗ foo785 ∗ foo91 ∗ foo29 ∗ foo104 ∗ foo683 ∗ foo97 ∗ foo880 ∗
  foo387 ∗ foo315 ∗ foo267 ∗ foo619 ∗ foo992 ∗ foo627 ∗ foo752 ∗ foo96 ∗ foo580 ∗ foo316 ∗
  foo748 ∗ foo498 ∗ foo336 ∗ foo916 ∗ foo930 ∗ foo215 ∗ foo37 ∗ foo459 ∗ foo325 ∗ foo625 ∗
  foo734 ∗ foo648 ∗ foo266 ∗ foo130 ∗ foo250 ∗ foo199 ∗ foo102 ∗ foo78 ∗ foo230 ∗ foo639 ∗
  foo10 ∗ foo729 ∗ foo574 ∗ foo559 ∗ foo369 ∗ foo696 ∗ foo997 ∗ foo35 ∗ foo892 ∗ foo58 ∗
  foo72 ∗ foo186 ∗ foo159 ∗ foo818 ∗ foo396 ∗ foo308 ∗ foo93 ∗ foo708 ∗ foo36 ∗ foo121 ∗
  foo105 ∗ foo871 ∗ foo79 ∗ foo549 ∗ foo665 ∗ foo601 ∗ foo938 ∗ foo320 ∗ foo564 ∗ foo247 ∗
  foo556 ∗ foo327 ∗ foo542 ∗ foo49 ∗ foo652 ∗ foo345 ∗ foo240 ∗ foo187 ∗ foo772 ∗ foo844 ∗
  foo135 ∗ foo219 ∗ foo873 ∗ foo996 ∗ foo963 ∗ foo289 ∗ foo839 ∗ foo74 ∗ foo565 ∗ foo889 ∗
  foo690 ∗ foo184 ∗ foo296 ∗ foo751 ∗ foo495 ∗ foo827 ∗ foo618 ∗ foo287 ∗ foo861 ∗ foo940 ∗
  foo669 ∗ foo655 ∗ foo89 ∗ foo201 ∗ foo504 ∗ foo812 ∗ foo164 ∗ foo763 ∗ foo353 ∗ foo444 ∗
  foo636 ∗ foo502 ∗ foo802 ∗ foo232 ∗ foo895 ∗ foo110 ∗ foo784 ∗ foo95 ∗ foo760 ∗ foo814 ∗
  foo590 ∗ foo82 ∗ foo286 ∗ foo174 ∗ foo736 ∗ foo503 ∗ foo819 ∗ foo131 ∗ foo419 ∗ foo900 ∗
  foo778 ∗ foo440 ∗ foo533 ∗ foo904 ∗ foo918 ∗ foo499 ∗ foo185 ∗ foo539 ∗ foo40 ∗ foo984 ∗
  foo840 ∗ foo492 ∗ foo265 ∗ foo536 ∗ foo771 ∗ foo684 ∗ foo487 ∗ foo465 ∗ foo637 ∗ foo318 ∗
  foo612 ∗ foo227 ∗ foo656 ∗ foo479 ∗ foo632 ∗ foo555 ∗ foo672 ∗ foo521 ∗ foo924 ∗ foo970 ∗
  foo585 ∗ foo107 ∗ foo511 ∗ foo704 ∗ foo496 ∗ foo75 ∗ foo261 ∗ foo540 ∗ foo181 ∗ foo112 ∗
  foo483 ∗ foo337 ∗ foo456 ∗ foo196 ∗ foo176 ∗ foo717 ∗ foo491 ∗ foo376 ∗ foo271 ∗ foo98 ∗
  foo721 ∗ foo350 ∗ foo24 ∗ foo413 ∗ foo686 ∗ foo136 ∗ foo48 ∗ foo275 ∗ foo86 ∗ foo838 ∗
  foo508 ∗ foo497 ∗ foo269 ∗ foo642 ∗ foo138 ∗ foo398 ∗ foo154 ∗ foo416 ∗ foo563 ∗ foo443 ∗
  foo421 ∗ foo407 ∗ foo848 ∗ foo980 ∗ foo68 ∗ foo405 ∗ foo457 ∗ foo691 ∗ foo937 ∗ foo790 ∗
  foo39 ∗ foo820 ∗ foo836 ∗ foo16 ∗ foo433 ∗ foo592 ∗ foo111 ∗ foo311 ∗ foo609 ∗ foo19 ∗
  foo877 ∗ foo125 ∗ foo83 ∗ foo561 ∗ foo223 ∗ foo816 ∗ foo777 ∗ foo512 ∗ foo451 ∗ foo472 ∗
  foo332 ∗ foo741 ∗ foo163 ∗ foo210 ∗ foo364 ∗ foo931 ∗ foo67 ∗ foo998 ∗ foo692 ∗ foo890 ∗
  foo659 ∗ foo979 ∗ foo764 ∗ foo160 ∗ foo458 ∗ foo702 ∗ foo576 ∗ foo558 ∗ foo8 ∗ foo122

abbrev rhs : hProp :=  foo82 ∗ foo31 ∗ foo266 ∗ foo744 ∗ foo647 ∗ foo70 ∗ foo948 ∗ foo977 ∗ foo943 ∗ foo536 ∗
  foo326 ∗ foo42 ∗ foo537 ∗ foo276 ∗ foo762 ∗ foo819 ∗ foo195 ∗ foo981 ∗ foo66 ∗ foo371 ∗
  foo588 ∗ foo1 ∗ foo146 ∗ foo301 ∗ foo697 ∗ foo91 ∗ foo824 ∗ foo407 ∗ foo215 ∗ foo525 ∗
  foo72 ∗ foo863 ∗ foo294 ∗ foo678 ∗ foo233 ∗ foo642 ∗ foo710 ∗ foo872 ∗ foo807 ∗ foo665 ∗
  foo249 ∗ foo2 ∗ foo971 ∗ foo431 ∗ foo51 ∗ foo998 ∗ foo497 ∗ foo989 ∗ foo256 ∗ foo547 ∗
  foo720 ∗ foo714 ∗ foo905 ∗ foo115 ∗ foo548 ∗ foo990 ∗ foo137 ∗ foo852 ∗ foo141 ∗ foo85 ∗
  foo279 ∗ foo757 ∗ foo491 ∗ foo459 ∗ foo129 ∗ foo889 ∗ foo985 ∗ foo344 ∗ foo973 ∗ foo392 ∗
  foo914 ∗ foo36 ∗ foo836 ∗ foo530 ∗ foo968 ∗ foo854 ∗ foo724 ∗ foo151 ∗ foo128 ∗ foo201 ∗
  foo520 ∗ foo505 ∗ foo597 ∗ foo328 ∗ foo812 ∗ foo288 ∗ foo287 ∗ foo360 ∗ foo15 ∗ foo58 ∗
  foo649 ∗ foo693 ∗ foo143 ∗ foo501 ∗ foo87 ∗ foo982 ∗ foo18 ∗ foo900 ∗ foo874 ∗ foo454 ∗
  foo277 ∗ foo57 ∗ foo319 ∗ foo34 ∗ foo361 ∗ foo563 ∗ foo168 ∗ foo771 ∗ foo602 ∗ foo41 ∗
  foo515 ∗ foo189 ∗ foo98 ∗ foo8 ∗ foo976 ∗ foo717 ∗ foo942 ∗ foo365 ∗ foo546 ∗ foo589 ∗
  foo452 ∗ foo531 ∗ foo366 ∗ foo709 ∗ foo733 ∗ foo615 ∗ foo404 ∗ foo821 ∗ foo173 ∗ foo19 ∗
  foo280 ∗ foo450 ∗ foo734 ∗ foo267 ∗ foo834 ∗ foo99 ∗ foo7 ∗ foo802 ∗ foo428 ∗ foo886 ∗
  foo621 ∗ foo785 ∗ foo631 ∗ foo492 ∗ foo810 ∗ foo884 ∗ foo911 ∗ foo434 ∗ foo937 ∗ foo440 ∗
  foo955 ∗ foo661 ∗ foo915 ∗ foo813 ∗ foo388 ∗ foo222 ∗ foo167 ∗ foo756 ∗ foo687 ∗ foo76 ∗
  foo312 ∗ foo238 ∗ foo882 ∗ foo561 ∗ foo544 ∗ foo627 ∗ foo804 ∗ foo690 ∗ foo846 ∗ foo262 ∗
  foo414 ∗ foo419 ∗ foo640 ∗ foo927 ∗ foo165 ∗ foo655 ∗ foo298 ∗ foo278 ∗ foo625 ∗ foo974 ∗
  foo89 ∗ foo185 ∗ foo83 ∗ foo816 ∗ foo576 ∗ foo138 ∗ foo441 ∗ foo730 ∗ foo901 ∗ foo481 ∗
  foo701 ∗ foo670 ∗ foo532 ∗ foo448 ∗ foo101 ∗ foo218 ∗ foo663 ∗ foo522 ∗ foo738 ∗ foo93 ∗
  foo363 ∗ foo928 ∗ foo136 ∗ foo234 ∗ foo230 ∗ foo910 ∗ foo198 ∗ foo393 ∗ foo477 ∗ foo958 ∗
  foo153 ∗ foo272 ∗ foo732 ∗ foo5 ∗ foo521 ∗ foo656 ∗ foo940 ∗ foo667 ∗ foo538 ∗ foo94 ∗
  foo320 ∗ foo300 ∗ foo186 ∗ foo429 ∗ foo423 ∗ foo767 ∗ foo983 ∗ foo953 ∗ foo758 ∗ foo545 ∗
  foo227 ∗ foo134 ∗ foo199 ∗ foo228 ∗ foo992 ∗ foo472 ∗ foo377 ∗ foo347 ∗ foo736 ∗ foo749 ∗
  foo381 ∗ foo599 ∗ foo851 ∗ foo334 ∗ foo628 ∗ foo12 ∗ foo314 ∗ foo871 ∗ foo766 ∗ foo207 ∗
  foo837 ∗ foo271 ∗ foo216 ∗ foo894 ∗ foo275 ∗ foo111 ∗ foo512 ∗ foo281 ∗ foo580 ∗ foo11 ∗
  foo750 ∗ foo14 ∗ foo399 ∗ foo652 ∗ foo303 ∗ foo944 ∗ foo828 ∗ foo118 ∗ foo356 ∗ foo607 ∗
  foo292 ∗ foo211 ∗ foo991 ∗ foo775 ∗ foo924 ∗ foo651 ∗ foo38 ∗ foo54 ∗ foo33 ∗ foo313 ∗
  foo297 ∗ foo410 ∗ foo4 ∗ foo282 ∗ foo171 ∗ foo81 ∗ foo778 ∗ foo142 ∗ foo645 ∗ foo321 ∗
  foo206 ∗ foo822 ∗ foo770 ∗ foo600 ∗ foo80 ∗ foo462 ∗ foo125 ∗ foo769 ∗ foo856 ∗ foo135 ∗
  foo792 ∗ foo403 ∗ foo509 ∗ foo35 ∗ foo77 ∗ foo144 ∗ foo585 ∗ foo754 ∗ foo578 ∗ foo451 ∗
  foo725 ∗ foo713 ∗ foo232 ∗ foo526 ∗ foo755 ∗ foo817 ∗ foo786 ∗ foo90 ∗ foo789 ∗ foo796 ∗
  foo560 ∗ foo782 ∗ foo959 ∗ foo150 ∗ foo194 ∗ foo333 ∗ foo718 ∗ foo374 ∗ foo735 ∗ foo184 ∗
  foo897 ∗ foo898 ∗ foo506 ∗ foo636 ∗ foo386 ∗ foo469 ∗ foo331 ∗ foo831 ∗ foo839 ∗ foo598 ∗
  foo747 ∗ foo791 ∗ foo40 ∗ foo692 ∗ foo933 ∗ foo113 ∗ foo925 ∗ foo464 ∗ foo741 ∗ foo169 ∗
  foo179 ∗ foo50 ∗ foo695 ∗ foo572 ∗ foo412 ∗ foo332 ∗ foo564 ∗ foo475 ∗ foo453 ∗ foo105 ∗
  foo684 ∗ foo427 ∗ foo584 ∗ foo253 ∗ foo610 ∗ foo746 ∗ foo550 ∗ foo269 ∗ foo248 ∗ foo870 ∗
  foo397 ∗ foo700 ∗ foo30 ∗ foo902 ∗ foo102 ∗ foo962 ∗ foo540 ∗ foo162 ∗ foo772 ∗ foo315 ∗
  foo818
  def rhs1 : hProp := foo61 ∗ foo844 ∗ foo657 ∗ foo117 ∗ foo979 ∗ foo327 ∗ foo21 ∗ foo825 ∗ foo939 ∗
  foo224 ∗ foo376 ∗ foo367 ∗ foo858 ∗ foo88 ∗ foo182 ∗ foo154 ∗ foo879 ∗ foo239 ∗ foo826 ∗
  foo601 ∗ foo59 ∗ foo763 ∗ foo352 ∗ foo869 ∗ foo592 ∗ foo350 ∗ foo860 ∗ foo330 ∗ foo616 ∗
  foo468 ∗ foo309 ∗ foo845 ∗ foo385 ∗ foo432 ∗ foo349 ∗ foo533 ∗ foo885 ∗ foo632 ∗ foo310 ∗
  foo304 ∗ foo183 ∗ foo196 ∗ foo370 ∗ foo68 ∗ foo382 ∗ foo6 ∗ foo461 ∗ foo781 ∗ foo574 ∗
  foo797 ∗ foo265 ∗ foo637 ∗ foo16 ∗ foo444 ∗ foo473 ∗ foo181 ∗ foo606 ∗ foo466 ∗ foo177 ∗
  foo205 ∗ foo555 ∗ foo226 ∗ foo528 ∗ foo798 ∗ foo100 ∗ foo784 ∗ foo622 ∗ foo567 ∗ foo119 ∗
  foo941 ∗ foo708 ∗ foo664 ∗ foo247 ∗ foo517 ∗ foo935 ∗ foo612 ∗ foo677 ∗ foo457 ∗ foo485 ∗
  foo912 ∗ foo231 ∗ foo110 ∗ foo46 ∗ foo161 ∗ foo861 ∗ foo608 ∗ foo950 ∗ foo853 ∗ foo433 ∗
  foo133 ∗ foo254 ∗ foo219 ∗ foo739 ∗ foo609 ∗ foo623 ∗ foo969 ∗ foo849 ∗ foo259 ∗ foo86 ∗
  foo345 ∗ foo37 ∗ foo519 ∗ foo838 ∗ foo938 ∗ foo480 ∗ foo987 ∗ foo455 ∗ foo702 ∗ foo716 ∗
  foo43 ∗ foo339 ∗ foo587 ∗ foo387 ∗ foo257 ∗ foo159 ∗ foo1000 ∗ foo541 ∗ foo121 ∗ foo246 ∗
  foo157 ∗ foo425 ∗ foo252 ∗ foo777 ∗ foo619 ∗ foo378 ∗ foo932 ∗ foo737 ∗ foo180 ∗ foo437 ∗
  foo127 ∗ foo229 ∗ foo39 ∗ foo788 ∗ foo712 ∗ foo614 ∗ foo383 ∗ foo934 ∗ foo47 ∗ foo722 ∗
  foo862 ∗ foo463 ∗ foo355 ∗ foo719 ∗ foo353 ∗ foo490 ∗ foo931 ∗ foo494 ∗ foo760 ∗ foo251 ∗
  foo152 ∗ foo881 ∗ foo436 ∗ foo558 ∗ foo172 ∗ foo398 ∗ foo435 ∗ foo106 ∗ foo49 ∗ foo761 ∗
  foo71 ∗ foo565 ∗ foo591 ∗ foo620 ∗ foo887 ∗ foo148 ∗ foo103 ∗ foo923 ∗ foo402 ∗ foo447 ∗
  foo244 ∗ foo742 ∗ foo527 ∗ foo641 ∗ foo918 ∗ foo126 ∗ foo507 ∗ foo160 ∗ foo986 ∗ foo458 ∗
  foo993 ∗ foo396 ∗ foo859 ∗ foo341 ∗ foo508 ∗ foo131 ∗ foo978 ∗ foo883 ∗ foo922 ∗ foo721 ∗
  foo704 ∗ foo806 ∗ foo411 ∗ foo676 ∗ foo235 ∗ foo688 ∗ foo123 ∗ foo270 ∗ foo654 ∗ foo965 ∗
  foo302 ∗ foo357 ∗ foo634 ∗ foo242 ∗ foo643 ∗ foo731 ∗ foo413 ∗ foo240 ∗ foo460 ∗ foo409 ∗
  foo740 ∗ foo323 ∗ foo803 ∗ foo679 ∗ foo213 ∗ foo850 ∗ foo660 ∗ foo95 ∗ foo972 ∗ foo190 ∗
  foo63 ∗ foo299 ∗ foo568 ∗ foo220 ∗ foo995 ∗ foo951 ∗ foo590 ∗ foo405 ∗ foo961 ∗ foo603 ∗
  foo840 ∗ foo140 ∗ foo107 ∗ foo966 ∗ foo368 ∗ foo891 ∗ foo175 ∗ foo170 ∗ foo122 ∗ foo635 ∗
  foo586 ∗ foo768 ∗ foo613 ∗ foo880 ∗ foo176 ∗ foo706 ∗ foo868 ∗ foo384 ∗ foo949 ∗ foo878 ∗
  foo56 ∗ foo202 ∗ foo867 ∗ foo899 ∗ foo245 ∗ foo241 ∗ foo963 ∗ foo84 ∗ foo203 ∗ foo748 ∗
  foo48 ∗ foo946 ∗ foo593 ∗ foo346 ∗ foo980 ∗ foo25 ∗ foo342 ∗ foo843 ∗ foo809 ∗ foo820 ∗
  foo483 ∗ foo596 ∗ foo554 ∗ foo658 ∗ foo470 ∗ foo223 ∗ foo648 ∗ foo964 ∗ foo482 ∗ foo264 ∗
  foo947 ∗ foo921 ∗ foo984 ∗ foo830 ∗ foo32 ∗ foo489 ∗ foo44 ∗ foo415 ∗ foo426 ∗ foo570 ∗
  foo22 ∗ foo639 ∗ foo373 ∗ foo145 ∗ foo283 ∗ foo164 ∗ foo581 ∗ foo306 ∗ foo305 ∗ foo624 ∗
  foo27 ∗ foo805 ∗ foo166 ∗ foo829 ∗ foo443 ∗ foo794 ∗ foo10 ∗ foo967 ∗ foo694 ∗ foo445 ∗
  foo510 ∗ foo994 ∗ foo104 ∗ foo553 ∗ foo261 ∗ foo543 ∗ foo698 ∗ foo295 ∗ foo217 ∗ foo400 ∗
  foo395 ∗ foo268 ∗ foo476 ∗ foo595 ∗ foo562 ∗ foo487 ∗ foo132 ∗ foo727 ∗ foo892 ∗ foo790 ∗
  foo96 ∗ foo919 ∗ foo318 ∗ foo776 ∗ foo45 ∗ foo866 ∗ foo500 ∗ foo372 ∗ foo416 ∗ foo406 ∗
  foo920 ∗ foo674 ∗ foo926 ∗ foo917 ∗ foo67 ∗ foo513 ∗ foo691 ∗ foo75 ∗ foo675 ∗ foo316 ∗
  foo53 ∗ foo286 ∗ foo751 ∗ foo147 ∗ foo662 ∗ foo424 ∗ foo204 ∗ foo225 ∗ foo250 ∗ foo260 ∗
  foo114 ∗ foo907 ∗ foo375 ∗ foo394 ∗ foo579 ∗ foo787 ∗ foo997 ∗ foo496 ∗ foo646 ∗ foo556 ∗
  foo696 ∗ foo669 ∗ foo743 ∗ foo191 ∗ foo124 ∗ foo779 ∗ foo888 ∗ foo337 ∗ foo116 ∗ foo362 ∗
  foo192 ∗ foo364 ∗ foo514 ∗ foo801 ∗ foo629 ∗ foo3 ∗ foo783 ∗ foo999 ∗ foo827 ∗ foo908 ∗
  foo906 ∗ foo499 ∗ foo668 ∗ foo842 ∗ foo291 ∗ foo516 ∗ foo780 ∗ foo672 ∗ foo488 ∗ foo212 ∗
  foo577 ∗ foo502 ∗ foo285 ∗ foo633 ∗ foo957 ∗ foo916 ∗ foo130 ∗ foo478 ∗ foo237 ∗ foo214 ∗
  foo808 ∗ foo187 ∗ foo456 ∗ foo20 ∗ foo78 ∗ foo671 ∗ foo210 ∗ foo559 ∗ foo208 ∗ foo317 ∗
  foo92 ∗ foo823 ∗ foo308 ∗ foo348 ∗ foo24 ∗ foo417 ∗ foo379 ∗ foo209 ∗ foo960 ∗ foo503 ∗
  foo442 ∗ foo120 ∗ foo571 ∗ foo156 ∗ foo549 ∗ foo936 ∗ foo703 ∗ foo26 ∗ foo795 ∗ foo322 ∗
  foo975 ∗ foo699 ∗ foo896 ∗ foo638 ∗ foo324 ∗ foo290 ∗ foo438 ∗ foo799 ∗ foo617 ∗ foo686 ∗
  foo471 ∗ foo793 ∗ foo855 ∗ foo723 ∗ foo351 ∗ foo707 ∗ foo518 ∗ foo498 ∗ foo873 ∗ foo474 ∗
  foo408 ∗ foo996 ∗ foo875 ∗ foo909 ∗ foo529 ∗ foo539 ∗ foo765 ∗ foo594 ∗ foo575 ∗ foo569 ∗
  foo626 ∗ foo197 ∗ foo449 ∗ foo685 ∗ foo401 ∗ foo359 ∗ foo673 ∗ foo446 ∗ foo343 ∗ foo542 ∗
  foo504 ∗ foo680 ∗ foo439 ∗ foo956 ∗ foo913 ∗ foo815 ∗ foo814 ∗ foo865 ∗ foo682 ∗ foo340 ∗
  foo835 ∗ foo29 ∗ foo659 ∗ foo293 ∗ foo221 ∗ foo726 ∗ foo811 ∗ foo369 ∗ foo890 ∗ foo390 ∗
  foo69 ∗ foo188 ∗ foo653 ∗ foo325 ∗ foo336 ∗ foo753 ∗ foo421 ∗ foo109 ∗ foo296 ∗ foo389 ∗
  foo800 ∗ foo391 ∗ foo263 ∗ foo273 ∗ foo329 ∗ foo833 ∗ foo484 ∗ foo773 ∗ foo17 ∗ foo149 ∗
  foo666 ∗ foo155 ∗ foo534 ∗ foo28 ∗ foo864 ∗ foo335 ∗ foo715 ∗ foo877 ∗ foo354 ∗ foo174 ∗
  foo551 ∗ foo954 ∗ foo904 ∗ foo139 ∗ foo358 ∗ foo841 ∗ foo9 ∗ foo583 ∗ foo893 ∗ foo618 ∗
  foo493 ∗ foo605 ∗ foo848 ∗ foo774 ∗ foo857 ∗ foo243 ∗ foo681 ∗ foo630 ∗ foo847 ∗ foo764 ∗
  foo23 ∗ foo60 ∗ foo552 ∗ foo952 ∗ foo274 ∗ foo524 ∗ foo420 ∗ foo604 ∗ foo311 ∗ foo523 ∗
  foo479 ∗ foo644 ∗ foo566 ∗ foo945 ∗ foo650 ∗ foo422 ∗ foo759 ∗ foo338 ∗ foo689 ∗ foo683 ∗
  foo236 ∗ foo64 ∗ foo418 ∗ foo895 ∗ foo486 ∗ foo930 ∗ foo13 ∗ foo611 ∗ foo62 ∗ foo112 ∗
  foo582 ∗ foo55 ∗ foo284 ∗ foo467 ∗ foo193 ∗ foo832 ∗ foo158 ∗ foo163 ∗ foo511 ∗ foo73 ∗
  foo557 ∗ foo711 ∗ foo728 ∗ foo258 ∗ foo97 ∗ foo535 ∗ foo74 ∗ foo52 ∗ foo465 ∗ foo380 ∗
  foo200 ∗ foo255 ∗ foo903 ∗ foo988 ∗ foo65 ∗ foo705 ∗ foo495 ∗ foo307 ∗ foo108 ∗ foo430 ∗
  foo970 ∗ foo178 ∗ foo573 ∗ foo745 ∗ foo752 ∗ foo729 ∗ foo876 ∗ foo289 ∗ foo79 ∗ foo929


#time
lemma q1000 :
   lhs ∗ lhs1==> rhs ∗ rhs1
 :=
by
  unfold lhs
  unfold lhs1
  unfold rhs1

  unfold rhs

  simp[hstar_assoc]

  start_time!
  xsimp'
  end_time!

/-
  start_time!
  xsimp'
  end_time!
-/
