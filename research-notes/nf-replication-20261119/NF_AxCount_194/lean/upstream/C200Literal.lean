module
public import C200Rows
public import NumericalEmitterChecking
@[expose] public section
/-! The input is the 3446-site register CFG decoded from the 200-state source file, split
at the exact entry and exit ordinals of the changed AX block. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace C200.Literal
open NF192.Numerical NF192.Emitter
def pre0 : List Instruction := [
  .dec 8 2 1, .jump 10, .inc 0 3, .dec 0 7 4, .inc 8 5, .inc 6 6,
  .jump 3, .dec 6 10 8, .inc 0 9, .jump 7, .dec 8 18 11, .inc 7 12,
  .dec 6 14 13, .jump 17, .dec 7 17 15, .inc 6 16, .jump 14, .jump 10,
  .dec 7 21 19, .inc 8 20, .jump 18, .dec 6 24 22, .inc 3 23, .jump 21,
  .dec 8 32 25, .inc 7 26, .dec 6 28 27, .jump 31, .dec 7 31 29, .inc 6 30,
  .jump 28, .jump 24, .dec 7 35 33, .inc 8 34, .jump 32, .dec 6 38 36,
  .inc 4 37, .jump 35, .dec 3 3374 39, .dec 3 3326 40]

def pre : List Instruction := [pre0].flatten
def mid0 : List Instruction := [
  .dec 8 48 41, .inc 7 42, .dec 6 44 43, .jump 47, .dec 7 47 45, .inc 6 46,
  .jump 44, .jump 40, .dec 7 51 49, .inc 8 50, .jump 48, .dec 6 54 52,
  .inc 5 53, .jump 51, .dec 1 57 55, .inc 6 56, .jump 54, .dec 2 60 58,
  .inc 1 59, .jump 57, .dec 1 64 61, .inc 7 62, .inc 6 63, .jump 60,
  .dec 6 70 65, .inc 7 66, .dec 6 69 67, .inc 1 68, .jump 66, .jump 60,
  .dec 7 73 71, .inc 2 72, .jump 70, .dec 3 77 74, .inc 6 75, .inc 1 76,
  .jump 73, .dec 6 80 78, .inc 3 79, .jump 77, .dec 1 83 81, .inc 6 82,
  .jump 80, .dec 2 86 84, .inc 1 85, .jump 83, .dec 1 90 87, .inc 7 88]

def mid1 : List Instruction := [
  .inc 6 89, .jump 86, .dec 6 96 91, .inc 7 92, .dec 6 95 93, .inc 1 94,
  .jump 92, .jump 86, .dec 7 99 97, .inc 2 98, .jump 96, .dec 4 103 100,
  .inc 6 101, .inc 1 102, .jump 99, .dec 6 106 104, .inc 4 105, .jump 103,
  .dec 8 114 107, .inc 7 108, .dec 6 110 109, .jump 113, .dec 7 113 111, .inc 6 112,
  .jump 110, .jump 106, .dec 7 117 115, .inc 8 116, .jump 114, .dec 6 120 118,
  .inc 4 119, .jump 117, .dec 2 128 121, .inc 7 122, .dec 6 124 123, .jump 127,
  .dec 7 127 125, .inc 6 126, .jump 124, .jump 120, .dec 7 131 129, .inc 2 130,
  .jump 128, .dec 1 135 132, .inc 7 133, .inc 6 134, .jump 131, .dec 6 141 136]

def mid2 : List Instruction := [
  .inc 7 137, .dec 6 140 138, .inc 1 139, .jump 137, .jump 131, .dec 7 145 142,
  .inc 1 143, .inc 1 144, .jump 141, .dec 1 148 146, .inc 6 147, .jump 145,
  .dec 2 151 149, .inc 1 150, .jump 148, .dec 1 155 152, .inc 7 153, .inc 6 154,
  .jump 151, .dec 6 161 156, .inc 7 157, .dec 6 160 158, .inc 1 159, .jump 157,
  .jump 151, .dec 7 164 162, .inc 2 163, .jump 161, .dec 4 168 165, .inc 6 166,
  .inc 1 167, .jump 164, .dec 6 171 169, .inc 4 170, .jump 168, .dec 2 179 172,
  .inc 7 173, .dec 6 175 174, .jump 178, .dec 7 178 176, .inc 6 177, .jump 175,
  .jump 171, .dec 7 182 180, .inc 2 181, .jump 179, .dec 1 186 183, .inc 7 184]

def mid3 : List Instruction := [
  .inc 6 185, .jump 182, .dec 6 192 187, .inc 7 188, .dec 6 191 189, .inc 1 190,
  .jump 188, .jump 182, .dec 7 196 193, .inc 1 194, .inc 1 195, .jump 192,
  .dec 1 199 197, .inc 6 198, .jump 196, .dec 2 202 200, .inc 1 201, .jump 199,
  .dec 1 206 203, .inc 7 204, .inc 6 205, .jump 202, .dec 6 212 207, .inc 7 208,
  .dec 6 211 209, .inc 1 210, .jump 208, .jump 202, .dec 7 215 213, .inc 2 214,
  .jump 212, .dec 4 219 216, .inc 6 217, .inc 1 218, .jump 215, .dec 6 222 220,
  .inc 4 221, .jump 219, .dec 1 225 223, .inc 6 224, .jump 222, .dec 2 228 226,
  .inc 1 227, .jump 225, .dec 1 232 229, .inc 7 230, .inc 6 231, .jump 228]

def mid4 : List Instruction := [
  .dec 6 238 233, .inc 7 234, .dec 6 237 235, .inc 1 236, .jump 234, .jump 228,
  .dec 7 241 239, .inc 2 240, .jump 238, .dec 3 245 242, .inc 6 243, .inc 1 244,
  .jump 241, .dec 6 248 246, .inc 3 247, .jump 245, .dec 2 256 249, .inc 7 250,
  .dec 6 252 251, .jump 255, .dec 7 255 253, .inc 6 254, .jump 252, .jump 248,
  .dec 7 259 257, .inc 2 258, .jump 256, .dec 1 263 260, .inc 7 261, .inc 6 262,
  .jump 259, .dec 6 269 264, .inc 7 265, .dec 6 268 266, .inc 1 267, .jump 265,
  .jump 259, .dec 7 273 270, .inc 1 271, .inc 1 272, .jump 269, .dec 1 276 274,
  .inc 6 275, .jump 273, .dec 2 279 277, .inc 1 278, .jump 276, .dec 1 283 280]

def mid5 : List Instruction := [
  .inc 7 281, .inc 6 282, .jump 279, .dec 6 289 284, .inc 7 285, .dec 6 288 286,
  .inc 1 287, .jump 285, .jump 279, .dec 7 292 290, .inc 2 291, .jump 289,
  .dec 5 296 293, .inc 6 294, .inc 1 295, .jump 292, .dec 6 299 297, .inc 5 298,
  .jump 296, .dec 1 302 300, .inc 6 301, .jump 299, .dec 2 305 303, .inc 1 304,
  .jump 302, .dec 1 309 306, .inc 7 307, .inc 6 308, .jump 305, .dec 6 315 310,
  .inc 7 311, .dec 6 314 312, .inc 1 313, .jump 311, .jump 305, .dec 7 318 316,
  .inc 2 317, .jump 315, .dec 3 322 319, .inc 6 320, .inc 1 321, .jump 318,
  .dec 6 325 323, .inc 3 324, .jump 322, .dec 2 333 326, .inc 7 327, .dec 6 329 328]

def mid6 : List Instruction := [
  .jump 332, .dec 7 332 330, .inc 6 331, .jump 329, .jump 325, .dec 7 336 334,
  .inc 2 335, .jump 333, .dec 1 340 337, .inc 7 338, .inc 6 339, .jump 336,
  .dec 6 346 341, .inc 7 342, .dec 6 345 343, .inc 1 344, .jump 342, .jump 336,
  .dec 7 350 347, .inc 1 348, .inc 1 349, .jump 346, .dec 2 358 351, .inc 7 352,
  .dec 6 354 353, .jump 357, .dec 7 357 355, .inc 6 356, .jump 354, .jump 350,
  .dec 7 361 359, .inc 2 360, .jump 358, .dec 1 365 362, .inc 7 363, .inc 6 364,
  .jump 361, .dec 6 371 366, .inc 7 367, .dec 6 370 368, .inc 1 369, .jump 367,
  .jump 361, .dec 7 375 372, .inc 1 373, .inc 1 374, .jump 371, .dec 2 383 376]

def mid7 : List Instruction := [
  .inc 7 377, .dec 6 379 378, .jump 382, .dec 7 382 380, .inc 6 381, .jump 379,
  .jump 375, .dec 7 386 384, .inc 2 385, .jump 383, .dec 1 390 387, .inc 7 388,
  .inc 6 389, .jump 386, .dec 6 396 391, .inc 7 392, .dec 6 395 393, .inc 1 394,
  .jump 392, .jump 386, .dec 7 400 397, .inc 1 398, .inc 1 399, .jump 396,
  .dec 1 403 401, .inc 6 402, .jump 400, .dec 2 406 404, .inc 1 405, .jump 403,
  .dec 1 410 407, .inc 7 408, .inc 6 409, .jump 406, .dec 6 416 411, .inc 7 412,
  .dec 6 415 413, .inc 1 414, .jump 412, .jump 406, .dec 7 419 417, .inc 2 418,
  .jump 416, .dec 4 423 420, .inc 6 421, .inc 1 422, .jump 419, .dec 6 426 424]

def mid8 : List Instruction := [
  .inc 4 425, .jump 423, .dec 1 429 427, .inc 6 428, .jump 426, .dec 2 432 430,
  .inc 1 431, .jump 429, .dec 1 436 433, .inc 7 434, .inc 6 435, .jump 432,
  .dec 6 442 437, .inc 7 438, .dec 6 441 439, .inc 1 440, .jump 438, .jump 432,
  .dec 7 445 443, .inc 2 444, .jump 442, .dec 5 449 446, .inc 6 447, .inc 1 448,
  .jump 445, .dec 6 452 450, .inc 5 451, .jump 449, .dec 2 460 453, .inc 7 454,
  .dec 6 456 455, .jump 459, .dec 7 459 457, .inc 6 458, .jump 456, .jump 452,
  .dec 7 463 461, .inc 2 462, .jump 460, .dec 1 467 464, .inc 7 465, .inc 6 466,
  .jump 463, .dec 6 473 468, .inc 7 469, .dec 6 472 470, .inc 1 471, .jump 469]

def mid9 : List Instruction := [
  .jump 463, .dec 7 477 474, .inc 1 475, .inc 1 476, .jump 473, .inc 1 478,
  .dec 1 481 479, .inc 6 480, .jump 478, .dec 2 484 482, .inc 1 483, .jump 481,
  .dec 1 488 485, .inc 7 486, .inc 6 487, .jump 484, .dec 6 494 489, .inc 7 490,
  .dec 6 493 491, .inc 1 492, .jump 490, .jump 484, .dec 7 497 495, .inc 2 496,
  .jump 494, .dec 5 501 498, .inc 6 499, .inc 1 500, .jump 497, .dec 6 504 502,
  .inc 5 503, .jump 501, .dec 2 512 505, .inc 7 506, .dec 6 508 507, .jump 511,
  .dec 7 511 509, .inc 6 510, .jump 508, .jump 504, .dec 7 515 513, .inc 2 514,
  .jump 512, .dec 1 519 516, .inc 7 517, .inc 6 518, .jump 515, .dec 6 525 520]

def mid10 : List Instruction := [
  .inc 7 521, .dec 6 524 522, .inc 1 523, .jump 521, .jump 515, .dec 7 529 526,
  .inc 1 527, .inc 1 528, .jump 525, .inc 1 530, .dec 1 533 531, .inc 6 532,
  .jump 530, .dec 2 536 534, .inc 1 535, .jump 533, .dec 1 540 537, .inc 7 538,
  .inc 6 539, .jump 536, .dec 6 546 541, .inc 7 542, .dec 6 545 543, .inc 1 544,
  .jump 542, .jump 536, .dec 7 549 547, .inc 2 548, .jump 546, .inc 1 550,
  .dec 1 553 551, .inc 6 552, .jump 550, .dec 2 556 554, .inc 1 555, .jump 553,
  .dec 1 560 557, .inc 7 558, .inc 6 559, .jump 556, .dec 6 566 561, .inc 7 562,
  .dec 6 565 563, .inc 1 564, .jump 562, .jump 556, .dec 7 569 567, .inc 2 568]

def mid11 : List Instruction := [
  .jump 566, .dec 1 572 570, .inc 6 571, .jump 569, .dec 2 575 573, .inc 1 574,
  .jump 572, .dec 1 579 576, .inc 7 577, .inc 6 578, .jump 575, .dec 6 585 580,
  .inc 7 581, .dec 6 584 582, .inc 1 583, .jump 581, .jump 575, .dec 7 588 586,
  .inc 2 587, .jump 585, .dec 4 592 589, .inc 6 590, .inc 1 591, .jump 588,
  .dec 6 595 593, .inc 4 594, .jump 592, .dec 2 603 596, .inc 7 597, .dec 6 599 598,
  .jump 602, .dec 7 602 600, .inc 6 601, .jump 599, .jump 595, .dec 7 606 604,
  .inc 2 605, .jump 603, .dec 1 610 607, .inc 7 608, .inc 6 609, .jump 606,
  .dec 6 616 611, .inc 7 612, .dec 6 615 613, .inc 1 614, .jump 612, .jump 606]

def mid12 : List Instruction := [
  .dec 7 620 617, .inc 1 618, .inc 1 619, .jump 616, .inc 1 621, .dec 1 624 622,
  .inc 6 623, .jump 621, .dec 2 627 625, .inc 1 626, .jump 624, .dec 1 631 628,
  .inc 7 629, .inc 6 630, .jump 627, .dec 6 637 632, .inc 7 633, .dec 6 636 634,
  .inc 1 635, .jump 633, .jump 627, .dec 7 640 638, .inc 2 639, .jump 637,
  .dec 5 644 641, .inc 6 642, .inc 1 643, .jump 640, .dec 6 647 645, .inc 5 646,
  .jump 644, .dec 2 655 648, .inc 7 649, .dec 6 651 650, .jump 654, .dec 7 654 652,
  .inc 6 653, .jump 651, .jump 647, .dec 7 658 656, .inc 2 657, .jump 655,
  .dec 1 662 659, .inc 7 660, .inc 6 661, .jump 658, .dec 6 668 663, .inc 7 664]

def mid13 : List Instruction := [
  .dec 6 667 665, .inc 1 666, .jump 664, .jump 658, .dec 7 672 669, .inc 1 670,
  .inc 1 671, .jump 668, .inc 1 673, .dec 2 681 674, .inc 7 675, .dec 6 677 676,
  .jump 680, .dec 7 680 678, .inc 6 679, .jump 677, .jump 673, .dec 7 684 682,
  .inc 2 683, .jump 681, .dec 1 688 685, .inc 7 686, .inc 6 687, .jump 684,
  .dec 6 694 689, .inc 7 690, .dec 6 693 691, .inc 1 692, .jump 690, .jump 684,
  .dec 7 698 695, .inc 1 696, .inc 1 697, .jump 694, .inc 1 699, .dec 2 707 700,
  .inc 7 701, .dec 6 703 702, .jump 706, .dec 7 706 704, .inc 6 705, .jump 703,
  .jump 699, .dec 7 710 708, .inc 2 709, .jump 707, .dec 1 714 711, .inc 7 712]

def mid14 : List Instruction := [
  .inc 6 713, .jump 710, .dec 6 720 715, .inc 7 716, .dec 6 719 717, .inc 1 718,
  .jump 716, .jump 710, .dec 7 724 721, .inc 1 722, .inc 1 723, .jump 720,
  .dec 1 727 725, .inc 6 726, .jump 724, .dec 2 730 728, .inc 1 729, .jump 727,
  .dec 1 734 731, .inc 7 732, .inc 6 733, .jump 730, .dec 6 740 735, .inc 7 736,
  .dec 6 739 737, .inc 1 738, .jump 736, .jump 730, .dec 7 743 741, .inc 2 742,
  .jump 740, .inc 1 744, .inc 1 745, .inc 1 746, .dec 1 749 747, .inc 6 748,
  .jump 746, .dec 2 752 750, .inc 1 751, .jump 749, .dec 1 756 753, .inc 7 754,
  .inc 6 755, .jump 752, .dec 6 762 757, .inc 7 758, .dec 6 761 759, .inc 1 760]

def mid15 : List Instruction := [
  .jump 758, .jump 752, .dec 7 765 763, .inc 2 764, .jump 762, .dec 2 773 766,
  .inc 7 767, .dec 6 769 768, .jump 772, .dec 7 772 770, .inc 6 771, .jump 769,
  .jump 765, .dec 7 776 774, .inc 2 775, .jump 773, .dec 1 780 777, .inc 7 778,
  .inc 6 779, .jump 776, .dec 6 786 781, .inc 7 782, .dec 6 785 783, .inc 1 784,
  .jump 782, .jump 776, .dec 7 790 787, .inc 1 788, .inc 1 789, .jump 786,
  .inc 1 791, .dec 1 794 792, .inc 6 793, .jump 791, .dec 2 797 795, .inc 1 796,
  .jump 794, .dec 1 801 798, .inc 7 799, .inc 6 800, .jump 797, .dec 6 807 802,
  .inc 7 803, .dec 6 806 804, .inc 1 805, .jump 803, .jump 797, .dec 7 810 808]

def mid16 : List Instruction := [
  .inc 2 809, .jump 807, .dec 2 818 811, .inc 7 812, .dec 6 814 813, .jump 817,
  .dec 7 817 815, .inc 6 816, .jump 814, .jump 810, .dec 7 821 819, .inc 2 820,
  .jump 818, .dec 1 825 822, .inc 7 823, .inc 6 824, .jump 821, .dec 6 831 826,
  .inc 7 827, .dec 6 830 828, .inc 1 829, .jump 827, .jump 821, .dec 7 835 832,
  .inc 1 833, .inc 1 834, .jump 831, .inc 1 836, .dec 1 839 837, .inc 6 838,
  .jump 836, .dec 2 842 840, .inc 1 841, .jump 839, .dec 1 846 843, .inc 7 844,
  .inc 6 845, .jump 842, .dec 6 852 847, .inc 7 848, .dec 6 851 849, .inc 1 850,
  .jump 848, .jump 842, .dec 7 855 853, .inc 2 854, .jump 852, .dec 3 859 856]

def mid17 : List Instruction := [
  .inc 6 857, .inc 1 858, .jump 855, .dec 6 862 860, .inc 3 861, .jump 859,
  .dec 2 870 863, .inc 7 864, .dec 6 866 865, .jump 869, .dec 7 869 867, .inc 6 868,
  .jump 866, .jump 862, .dec 7 873 871, .inc 2 872, .jump 870, .dec 1 877 874,
  .inc 7 875, .inc 6 876, .jump 873, .dec 6 883 878, .inc 7 879, .dec 6 882 880,
  .inc 1 881, .jump 879, .jump 873, .dec 7 887 884, .inc 1 885, .inc 1 886,
  .jump 883, .inc 1 888, .dec 1 891 889, .inc 6 890, .jump 888, .dec 2 894 892,
  .inc 1 893, .jump 891, .dec 1 898 895, .inc 7 896, .inc 6 897, .jump 894,
  .dec 6 904 899, .inc 7 900, .dec 6 903 901, .inc 1 902, .jump 900, .jump 894]

def mid18 : List Instruction := [
  .dec 7 907 905, .inc 2 906, .jump 904, .dec 4 911 908, .inc 6 909, .inc 1 910,
  .jump 907, .dec 6 914 912, .inc 4 913, .jump 911, .dec 2 922 915, .inc 7 916,
  .dec 6 918 917, .jump 921, .dec 7 921 919, .inc 6 920, .jump 918, .jump 914,
  .dec 7 925 923, .inc 2 924, .jump 922, .dec 1 929 926, .inc 7 927, .inc 6 928,
  .jump 925, .dec 6 935 930, .inc 7 931, .dec 6 934 932, .inc 1 933, .jump 931,
  .jump 925, .dec 7 939 936, .inc 1 937, .inc 1 938, .jump 935, .inc 1 940,
  .dec 1 943 941, .inc 6 942, .jump 940, .dec 2 946 944, .inc 1 945, .jump 943,
  .dec 1 950 947, .inc 7 948, .inc 6 949, .jump 946, .dec 6 956 951, .inc 7 952]

def mid19 : List Instruction := [
  .dec 6 955 953, .inc 1 954, .jump 952, .jump 946, .dec 7 959 957, .inc 2 958,
  .jump 956, .dec 5 963 960, .inc 6 961, .inc 1 962, .jump 959, .dec 6 966 964,
  .inc 5 965, .jump 963, .dec 2 974 967, .inc 7 968, .dec 6 970 969, .jump 973,
  .dec 7 973 971, .inc 6 972, .jump 970, .jump 966, .dec 7 977 975, .inc 2 976,
  .jump 974, .dec 1 981 978, .inc 7 979, .inc 6 980, .jump 977, .dec 6 987 982,
  .inc 7 983, .dec 6 986 984, .inc 1 985, .jump 983, .jump 977, .dec 7 991 988,
  .inc 1 989, .inc 1 990, .jump 987, .inc 1 992, .dec 1 995 993, .inc 6 994,
  .jump 992, .dec 2 998 996, .inc 1 997, .jump 995, .dec 1 1002 999, .inc 7 1000]

def mid20 : List Instruction := [
  .inc 6 1001, .jump 998, .dec 6 1008 1003, .inc 7 1004, .dec 6 1007 1005, .inc 1 1006,
  .jump 1004, .jump 998, .dec 7 1011 1009, .inc 2 1010, .jump 1008, .dec 3 1015 1012,
  .inc 6 1013, .inc 1 1014, .jump 1011, .dec 6 1018 1016, .inc 3 1017, .jump 1015,
  .dec 1 1021 1019, .inc 6 1020, .jump 1018, .dec 2 1024 1022, .inc 1 1023, .jump 1021,
  .dec 1 1028 1025, .inc 7 1026, .inc 6 1027, .jump 1024, .dec 6 1034 1029, .inc 7 1030,
  .dec 6 1033 1031, .inc 1 1032, .jump 1030, .jump 1024, .dec 7 1037 1035, .inc 2 1036,
  .jump 1034, .dec 5 1041 1038, .inc 6 1039, .inc 1 1040, .jump 1037, .dec 6 1044 1042,
  .inc 5 1043, .jump 1041, .dec 1 1047 1045, .inc 6 1046, .jump 1044, .dec 2 1050 1048]

def mid21 : List Instruction := [
  .inc 1 1049, .jump 1047, .dec 1 1054 1051, .inc 7 1052, .inc 6 1053, .jump 1050,
  .dec 6 1060 1055, .inc 7 1056, .dec 6 1059 1057, .inc 1 1058, .jump 1056, .jump 1050,
  .dec 7 1063 1061, .inc 2 1062, .jump 1060, .dec 5 1067 1064, .inc 6 1065, .inc 1 1066,
  .jump 1063, .dec 6 1070 1068, .inc 5 1069, .jump 1067, .dec 2 1078 1071, .inc 7 1072,
  .dec 6 1074 1073, .jump 1077, .dec 7 1077 1075, .inc 6 1076, .jump 1074, .jump 1070,
  .dec 7 1081 1079, .inc 2 1080, .jump 1078, .dec 1 1085 1082, .inc 7 1083, .inc 6 1084,
  .jump 1081, .dec 6 1091 1086, .inc 7 1087, .dec 6 1090 1088, .inc 1 1089, .jump 1087,
  .jump 1081, .dec 7 1095 1092, .inc 1 1093, .inc 1 1094, .jump 1091, .inc 1 1096]

def mid22 : List Instruction := [
  .inc 1 1097, .dec 2 1105 1098, .inc 7 1099, .dec 6 1101 1100, .jump 1104, .dec 7 1104 1102,
  .inc 6 1103, .jump 1101, .jump 1097, .dec 7 1108 1106, .inc 2 1107, .jump 1105,
  .dec 1 1112 1109, .inc 7 1110, .inc 6 1111, .jump 1108, .dec 6 1118 1113, .inc 7 1114,
  .dec 6 1117 1115, .inc 1 1116, .jump 1114, .jump 1108, .dec 7 1122 1119, .inc 1 1120,
  .inc 1 1121, .jump 1118, .inc 1 1123, .dec 1 1126 1124, .inc 6 1125, .jump 1123,
  .dec 2 1129 1127, .inc 1 1128, .jump 1126, .dec 1 1133 1130, .inc 7 1131, .inc 6 1132,
  .jump 1129, .dec 6 1139 1134, .inc 7 1135, .dec 6 1138 1136, .inc 1 1137, .jump 1135,
  .jump 1129, .dec 7 1142 1140, .inc 2 1141, .jump 1139, .dec 4 1146 1143, .inc 6 1144]

def mid23 : List Instruction := [
  .inc 1 1145, .jump 1142, .dec 6 1149 1147, .inc 4 1148, .jump 1146, .dec 1 1152 1150,
  .inc 6 1151, .jump 1149, .dec 2 1155 1153, .inc 1 1154, .jump 1152, .dec 1 1159 1156,
  .inc 7 1157, .inc 6 1158, .jump 1155, .dec 6 1165 1160, .inc 7 1161, .dec 6 1164 1162,
  .inc 1 1163, .jump 1161, .jump 1155, .dec 7 1168 1166, .inc 2 1167, .jump 1165,
  .dec 5 1172 1169, .inc 6 1170, .inc 1 1171, .jump 1168, .dec 6 1175 1173, .inc 5 1174,
  .jump 1172, .dec 2 1183 1176, .inc 7 1177, .dec 6 1179 1178, .jump 1182, .dec 7 1182 1180,
  .inc 6 1181, .jump 1179, .jump 1175, .dec 7 1186 1184, .inc 2 1185, .jump 1183,
  .dec 1 1190 1187, .inc 7 1188, .inc 6 1189, .jump 1186, .dec 6 1196 1191, .inc 7 1192]

def mid24 : List Instruction := [
  .dec 6 1195 1193, .inc 1 1194, .jump 1192, .jump 1186, .dec 7 1200 1197, .inc 1 1198,
  .inc 1 1199, .jump 1196, .inc 1 1201, .dec 2 1209 1202, .inc 7 1203, .dec 6 1205 1204,
  .jump 1208, .dec 7 1208 1206, .inc 6 1207, .jump 1205, .jump 1201, .dec 7 1212 1210,
  .inc 2 1211, .jump 1209, .dec 1 1216 1213, .inc 7 1214, .inc 6 1215, .jump 1212,
  .dec 6 1222 1217, .inc 7 1218, .dec 6 1221 1219, .inc 1 1220, .jump 1218, .jump 1212,
  .dec 7 1226 1223, .inc 1 1224, .inc 1 1225, .jump 1222, .inc 1 1227, .dec 2 1235 1228,
  .inc 7 1229, .dec 6 1231 1230, .jump 1234, .dec 7 1234 1232, .inc 6 1233, .jump 1231,
  .jump 1227, .dec 7 1238 1236, .inc 2 1237, .jump 1235, .dec 1 1242 1239, .inc 7 1240]

def mid25 : List Instruction := [
  .inc 6 1241, .jump 1238, .dec 6 1248 1243, .inc 7 1244, .dec 6 1247 1245, .inc 1 1246,
  .jump 1244, .jump 1238, .dec 7 1252 1249, .inc 1 1250, .inc 1 1251, .jump 1248,
  .inc 1 1253, .dec 1 1256 1254, .inc 6 1255, .jump 1253, .dec 2 1259 1257, .inc 1 1258,
  .jump 1256, .dec 1 1263 1260, .inc 7 1261, .inc 6 1262, .jump 1259, .dec 6 1269 1264,
  .inc 7 1265, .dec 6 1268 1266, .inc 1 1267, .jump 1265, .jump 1259, .dec 7 1272 1270,
  .inc 2 1271, .jump 1269, .dec 5 1276 1273, .inc 6 1274, .inc 1 1275, .jump 1272,
  .dec 6 1279 1277, .inc 5 1278, .jump 1276, .dec 1 1282 1280, .inc 6 1281, .jump 1279,
  .dec 2 1285 1283, .inc 1 1284, .jump 1282, .dec 1 1289 1286, .inc 7 1287, .inc 6 1288]

def mid26 : List Instruction := [
  .jump 1285, .dec 6 1295 1290, .inc 7 1291, .dec 6 1294 1292, .inc 1 1293, .jump 1291,
  .jump 1285, .dec 7 1298 1296, .inc 2 1297, .jump 1295, .dec 5 1302 1299, .inc 6 1300,
  .inc 1 1301, .jump 1298, .dec 6 1305 1303, .inc 5 1304, .jump 1302, .dec 2 1313 1306,
  .inc 7 1307, .dec 6 1309 1308, .jump 1312, .dec 7 1312 1310, .inc 6 1311, .jump 1309,
  .jump 1305, .dec 7 1316 1314, .inc 2 1315, .jump 1313, .dec 1 1320 1317, .inc 7 1318,
  .inc 6 1319, .jump 1316, .dec 6 1326 1321, .inc 7 1322, .dec 6 1325 1323, .inc 1 1324,
  .jump 1322, .jump 1316, .dec 7 1330 1327, .inc 1 1328, .inc 1 1329, .jump 1326,
  .inc 1 1331, .inc 1 1332, .dec 1 1335 1333, .inc 6 1334, .jump 1332, .dec 2 1338 1336]

def mid27 : List Instruction := [
  .inc 1 1337, .jump 1335, .dec 1 1342 1339, .inc 7 1340, .inc 6 1341, .jump 1338,
  .dec 6 1348 1343, .inc 7 1344, .dec 6 1347 1345, .inc 1 1346, .jump 1344, .jump 1338,
  .dec 7 1351 1349, .inc 2 1350, .jump 1348, .dec 4 1355 1352, .inc 6 1353, .inc 1 1354,
  .jump 1351, .dec 6 1358 1356, .inc 4 1357, .jump 1355, .dec 2 1366 1359, .inc 7 1360,
  .dec 6 1362 1361, .jump 1365, .dec 7 1365 1363, .inc 6 1364, .jump 1362, .jump 1358,
  .dec 7 1369 1367, .inc 2 1368, .jump 1366, .dec 1 1373 1370, .inc 7 1371, .inc 6 1372,
  .jump 1369, .dec 6 1379 1374, .inc 7 1375, .dec 6 1378 1376, .inc 1 1377, .jump 1375,
  .jump 1369, .dec 7 1383 1380, .inc 1 1381, .inc 1 1382, .jump 1379, .inc 1 1384]

def mid28 : List Instruction := [
  .dec 1 1387 1385, .inc 6 1386, .jump 1384, .dec 2 1390 1388, .inc 1 1389, .jump 1387,
  .dec 1 1394 1391, .inc 7 1392, .inc 6 1393, .jump 1390, .dec 6 1400 1395, .inc 7 1396,
  .dec 6 1399 1397, .inc 1 1398, .jump 1396, .jump 1390, .dec 7 1403 1401, .inc 2 1402,
  .jump 1400, .dec 5 1407 1404, .inc 6 1405, .inc 1 1406, .jump 1403, .dec 6 1410 1408,
  .inc 5 1409, .jump 1407, .dec 2 1418 1411, .inc 7 1412, .dec 6 1414 1413, .jump 1417,
  .dec 7 1417 1415, .inc 6 1416, .jump 1414, .jump 1410, .dec 7 1421 1419, .inc 2 1420,
  .jump 1418, .dec 1 1425 1422, .inc 7 1423, .inc 6 1424, .jump 1421, .dec 6 1431 1426,
  .inc 7 1427, .dec 6 1430 1428, .inc 1 1429, .jump 1427, .jump 1421, .dec 7 1435 1432]

def mid29 : List Instruction := [
  .inc 1 1433, .inc 1 1434, .jump 1431, .inc 1 1436, .dec 1 1439 1437, .inc 6 1438,
  .jump 1436, .dec 2 1442 1440, .inc 1 1441, .jump 1439, .dec 1 1446 1443, .inc 7 1444,
  .inc 6 1445, .jump 1442, .dec 6 1452 1447, .inc 7 1448, .dec 6 1451 1449, .inc 1 1450,
  .jump 1448, .jump 1442, .dec 7 1455 1453, .inc 2 1454, .jump 1452, .dec 4 1459 1456,
  .inc 6 1457, .inc 1 1458, .jump 1455, .dec 6 1462 1460, .inc 4 1461, .jump 1459,
  .dec 1 1465 1463, .inc 6 1464, .jump 1462, .dec 2 1468 1466, .inc 1 1467, .jump 1465,
  .dec 1 1472 1469, .inc 7 1470, .inc 6 1471, .jump 1468, .dec 6 1478 1473, .inc 7 1474,
  .dec 6 1477 1475, .inc 1 1476, .jump 1474, .jump 1468, .dec 7 1481 1479, .inc 2 1480]

def mid30 : List Instruction := [
  .jump 1478, .dec 5 1485 1482, .inc 6 1483, .inc 1 1484, .jump 1481, .dec 6 1488 1486,
  .inc 5 1487, .jump 1485, .dec 2 1496 1489, .inc 7 1490, .dec 6 1492 1491, .jump 1495,
  .dec 7 1495 1493, .inc 6 1494, .jump 1492, .jump 1488, .dec 7 1499 1497, .inc 2 1498,
  .jump 1496, .dec 1 1503 1500, .inc 7 1501, .inc 6 1502, .jump 1499, .dec 6 1509 1504,
  .inc 7 1505, .dec 6 1508 1506, .inc 1 1507, .jump 1505, .jump 1499, .dec 7 1513 1510,
  .inc 1 1511, .inc 1 1512, .jump 1509, .inc 1 1514, .dec 1 1517 1515, .inc 6 1516,
  .jump 1514, .dec 2 1520 1518, .inc 1 1519, .jump 1517, .dec 1 1524 1521, .inc 7 1522,
  .inc 6 1523, .jump 1520, .dec 6 1530 1525, .inc 7 1526, .dec 6 1529 1527, .inc 1 1528]

def mid31 : List Instruction := [
  .jump 1526, .jump 1520, .dec 7 1533 1531, .inc 2 1532, .jump 1530, .dec 4 1537 1534,
  .inc 6 1535, .inc 1 1536, .jump 1533, .dec 6 1540 1538, .inc 4 1539, .jump 1537,
  .dec 1 1543 1541, .inc 6 1542, .jump 1540, .dec 2 1546 1544, .inc 1 1545, .jump 1543,
  .dec 1 1550 1547, .inc 7 1548, .inc 6 1549, .jump 1546, .dec 6 1556 1551, .inc 7 1552,
  .dec 6 1555 1553, .inc 1 1554, .jump 1552, .jump 1546, .dec 7 1559 1557, .inc 2 1558,
  .jump 1556, .dec 3 1563 1560, .inc 6 1561, .inc 1 1562, .jump 1559, .dec 6 1566 1564,
  .inc 3 1565, .jump 1563, .dec 2 1574 1567, .inc 7 1568, .dec 6 1570 1569, .jump 1573,
  .dec 7 1573 1571, .inc 6 1572, .jump 1570, .jump 1566, .dec 7 1577 1575, .inc 2 1576]

def mid32 : List Instruction := [
  .jump 1574, .dec 1 1581 1578, .inc 7 1579, .inc 6 1580, .jump 1577, .dec 6 1587 1582,
  .inc 7 1583, .dec 6 1586 1584, .inc 1 1585, .jump 1583, .jump 1577, .dec 7 1591 1588,
  .inc 1 1589, .inc 1 1590, .jump 1587, .inc 1 1592, .dec 1 1595 1593, .inc 6 1594,
  .jump 1592, .dec 2 1598 1596, .inc 1 1597, .jump 1595, .dec 1 1602 1599, .inc 7 1600,
  .inc 6 1601, .jump 1598, .dec 6 1608 1603, .inc 7 1604, .dec 6 1607 1605, .inc 1 1606,
  .jump 1604, .jump 1598, .dec 7 1611 1609, .inc 2 1610, .jump 1608, .dec 3 1615 1612,
  .inc 6 1613, .inc 1 1614, .jump 1611, .dec 6 1618 1616, .inc 3 1617, .jump 1615,
  .dec 1 1621 1619, .inc 6 1620, .jump 1618, .dec 2 1624 1622, .inc 1 1623, .jump 1621]

def mid33 : List Instruction := [
  .dec 1 1628 1625, .inc 7 1626, .inc 6 1627, .jump 1624, .dec 6 1634 1629, .inc 7 1630,
  .dec 6 1633 1631, .inc 1 1632, .jump 1630, .jump 1624, .dec 7 1637 1635, .inc 2 1636,
  .jump 1634, .dec 5 1641 1638, .inc 6 1639, .inc 1 1640, .jump 1637, .dec 6 1644 1642,
  .inc 5 1643, .jump 1641, .dec 2 1652 1645, .inc 7 1646, .dec 6 1648 1647, .jump 1651,
  .dec 7 1651 1649, .inc 6 1650, .jump 1648, .jump 1644, .dec 7 1655 1653, .inc 2 1654,
  .jump 1652, .dec 1 1659 1656, .inc 7 1657, .inc 6 1658, .jump 1655, .dec 6 1665 1660,
  .inc 7 1661, .dec 6 1664 1662, .inc 1 1663, .jump 1661, .jump 1655, .dec 7 1669 1666,
  .inc 1 1667, .inc 1 1668, .jump 1665, .inc 1 1670, .dec 2 1678 1671, .inc 7 1672]

def mid34 : List Instruction := [
  .dec 6 1674 1673, .jump 1677, .dec 7 1677 1675, .inc 6 1676, .jump 1674, .jump 1670,
  .dec 7 1681 1679, .inc 2 1680, .jump 1678, .dec 1 1685 1682, .inc 7 1683, .inc 6 1684,
  .jump 1681, .dec 6 1691 1686, .inc 7 1687, .dec 6 1690 1688, .inc 1 1689, .jump 1687,
  .jump 1681, .dec 7 1695 1692, .inc 1 1693, .inc 1 1694, .jump 1691, .dec 2 1703 1696,
  .inc 7 1697, .dec 6 1699 1698, .jump 1702, .dec 7 1702 1700, .inc 6 1701, .jump 1699,
  .jump 1695, .dec 7 1706 1704, .inc 2 1705, .jump 1703, .dec 1 1710 1707, .inc 7 1708,
  .inc 6 1709, .jump 1706, .dec 6 1716 1711, .inc 7 1712, .dec 6 1715 1713, .inc 1 1714,
  .jump 1712, .jump 1706, .dec 7 1720 1717, .inc 1 1718, .inc 1 1719, .jump 1716]

def mid35 : List Instruction := [
  .dec 1 1723 1721, .inc 6 1722, .jump 1720, .dec 2 1726 1724, .inc 1 1725, .jump 1723,
  .dec 1 1730 1727, .inc 7 1728, .inc 6 1729, .jump 1726, .dec 6 1736 1731, .inc 7 1732,
  .dec 6 1735 1733, .inc 1 1734, .jump 1732, .jump 1726, .dec 7 1739 1737, .inc 2 1738,
  .jump 1736, .dec 4 1743 1740, .inc 6 1741, .inc 1 1742, .jump 1739, .dec 6 1746 1744,
  .inc 4 1745, .jump 1743, .dec 1 1749 1747, .inc 6 1748, .jump 1746, .dec 2 1752 1750,
  .inc 1 1751, .jump 1749, .dec 1 1756 1753, .inc 7 1754, .inc 6 1755, .jump 1752,
  .dec 6 1762 1757, .inc 7 1758, .dec 6 1761 1759, .inc 1 1760, .jump 1758, .jump 1752,
  .dec 7 1765 1763, .inc 2 1764, .jump 1762, .dec 5 1769 1766, .inc 6 1767, .inc 1 1768]

def mid36 : List Instruction := [
  .jump 1765, .dec 6 1772 1770, .inc 5 1771, .jump 1769, .dec 2 1780 1773, .inc 7 1774,
  .dec 6 1776 1775, .jump 1779, .dec 7 1779 1777, .inc 6 1778, .jump 1776, .jump 1772,
  .dec 7 1783 1781, .inc 2 1782, .jump 1780, .dec 1 1787 1784, .inc 7 1785, .inc 6 1786,
  .jump 1783, .dec 6 1793 1788, .inc 7 1789, .dec 6 1792 1790, .inc 1 1791, .jump 1789,
  .jump 1783, .dec 7 1797 1794, .inc 1 1795, .inc 1 1796, .jump 1793, .inc 1 1798,
  .dec 1 1801 1799, .inc 6 1800, .jump 1798, .dec 2 1804 1802, .inc 1 1803, .jump 1801,
  .dec 1 1808 1805, .inc 7 1806, .inc 6 1807, .jump 1804, .dec 6 1814 1809, .inc 7 1810,
  .dec 6 1813 1811, .inc 1 1812, .jump 1810, .jump 1804, .dec 7 1817 1815, .inc 2 1816]

def mid37 : List Instruction := [
  .jump 1814, .dec 5 1821 1818, .inc 6 1819, .inc 1 1820, .jump 1817, .dec 6 1824 1822,
  .inc 5 1823, .jump 1821, .dec 2 1832 1825, .inc 7 1826, .dec 6 1828 1827, .jump 1831,
  .dec 7 1831 1829, .inc 6 1830, .jump 1828, .jump 1824, .dec 7 1835 1833, .inc 2 1834,
  .jump 1832, .dec 1 1839 1836, .inc 7 1837, .inc 6 1838, .jump 1835, .dec 6 1845 1840,
  .inc 7 1841, .dec 6 1844 1842, .inc 1 1843, .jump 1841, .jump 1835, .dec 7 1849 1846,
  .inc 1 1847, .inc 1 1848, .jump 1845, .inc 1 1850, .dec 1 1853 1851, .inc 6 1852,
  .jump 1850, .dec 2 1856 1854, .inc 1 1855, .jump 1853, .dec 1 1860 1857, .inc 7 1858,
  .inc 6 1859, .jump 1856, .dec 6 1866 1861, .inc 7 1862, .dec 6 1865 1863, .inc 1 1864]

def mid38 : List Instruction := [
  .jump 1862, .jump 1856, .dec 7 1869 1867, .inc 2 1868, .jump 1866, .inc 1 1870,
  .inc 1 1871, .inc 1 1872, .dec 2 1880 1873, .inc 7 1874, .dec 6 1876 1875, .jump 1879,
  .dec 7 1879 1877, .inc 6 1878, .jump 1876, .jump 1872, .dec 7 1883 1881, .inc 2 1882,
  .jump 1880, .dec 1 1887 1884, .inc 7 1885, .inc 6 1886, .jump 1883, .dec 6 1893 1888,
  .inc 7 1889, .dec 6 1892 1890, .inc 1 1891, .jump 1889, .jump 1883, .dec 7 1897 1894,
  .inc 1 1895, .inc 1 1896, .jump 1893, .dec 1 1900 1898, .inc 6 1899, .jump 1897,
  .dec 2 1903 1901, .inc 1 1902, .jump 1900, .dec 1 1907 1904, .inc 7 1905, .inc 6 1906,
  .jump 1903, .dec 6 1913 1908, .inc 7 1909, .dec 6 1912 1910, .inc 1 1911, .jump 1909]

def mid39 : List Instruction := [
  .jump 1903, .dec 7 1916 1914, .inc 2 1915, .jump 1913, .inc 1 1917, .inc 1 1918,
  .inc 1 1919, .dec 1 1922 1920, .inc 6 1921, .jump 1919, .dec 2 1925 1923, .inc 1 1924,
  .jump 1922, .dec 1 1929 1926, .inc 7 1927, .inc 6 1928, .jump 1925, .dec 6 1935 1930,
  .inc 7 1931, .dec 6 1934 1932, .inc 1 1933, .jump 1931, .jump 1925, .dec 7 1938 1936,
  .inc 2 1937, .jump 1935, .dec 1 1941 1939, .inc 6 1940, .jump 1938, .dec 2 1944 1942,
  .inc 1 1943, .jump 1941, .dec 1 1948 1945, .inc 7 1946, .inc 6 1947, .jump 1944,
  .dec 6 1954 1949, .inc 7 1950, .dec 6 1953 1951, .inc 1 1952, .jump 1950, .jump 1944,
  .dec 7 1957 1955, .inc 2 1956, .jump 1954, .dec 4 1961 1958, .inc 6 1959, .inc 1 1960]

def mid40 : List Instruction := [
  .jump 1957, .dec 6 1964 1962, .inc 4 1963, .jump 1961, .dec 2 1972 1965, .inc 7 1966,
  .dec 6 1968 1967, .jump 1971, .dec 7 1971 1969, .inc 6 1970, .jump 1968, .jump 1964,
  .dec 7 1975 1973, .inc 2 1974, .jump 1972, .dec 1 1979 1976, .inc 7 1977, .inc 6 1978,
  .jump 1975, .dec 6 1985 1980, .inc 7 1981, .dec 6 1984 1982, .inc 1 1983, .jump 1981,
  .jump 1975, .dec 7 1989 1986, .inc 1 1987, .inc 1 1988, .jump 1985, .inc 1 1990,
  .dec 1 1993 1991, .inc 6 1992, .jump 1990, .dec 2 1996 1994, .inc 1 1995, .jump 1993,
  .dec 1 2000 1997, .inc 7 1998, .inc 6 1999, .jump 1996, .dec 6 2006 2001, .inc 7 2002,
  .dec 6 2005 2003, .inc 1 2004, .jump 2002, .jump 1996, .dec 7 2009 2007, .inc 2 2008]

def mid41 : List Instruction := [
  .jump 2006, .dec 5 2013 2010, .inc 6 2011, .inc 1 2012, .jump 2009, .dec 6 2016 2014,
  .inc 5 2015, .jump 2013, .dec 2 2024 2017, .inc 7 2018, .dec 6 2020 2019, .jump 2023,
  .dec 7 2023 2021, .inc 6 2022, .jump 2020, .jump 2016, .dec 7 2027 2025, .inc 2 2026,
  .jump 2024, .dec 1 2031 2028, .inc 7 2029, .inc 6 2030, .jump 2027, .dec 6 2037 2032,
  .inc 7 2033, .dec 6 2036 2034, .inc 1 2035, .jump 2033, .jump 2027, .dec 7 2041 2038,
  .inc 1 2039, .inc 1 2040, .jump 2037, .inc 1 2042, .dec 2 2050 2043, .inc 7 2044,
  .dec 6 2046 2045, .jump 2049, .dec 7 2049 2047, .inc 6 2048, .jump 2046, .jump 2042,
  .dec 7 2053 2051, .inc 2 2052, .jump 2050, .dec 1 2057 2054, .inc 7 2055, .inc 6 2056]

def mid42 : List Instruction := [
  .jump 2053, .dec 6 2063 2058, .inc 7 2059, .dec 6 2062 2060, .inc 1 2061, .jump 2059,
  .jump 2053, .dec 7 2067 2064, .inc 1 2065, .inc 1 2066, .jump 2063, .inc 1 2068,
  .dec 2 2076 2069, .inc 7 2070, .dec 6 2072 2071, .jump 2075, .dec 7 2075 2073, .inc 6 2074,
  .jump 2072, .jump 2068, .dec 7 2079 2077, .inc 2 2078, .jump 2076, .dec 1 2083 2080,
  .inc 7 2081, .inc 6 2082, .jump 2079, .dec 6 2089 2084, .inc 7 2085, .dec 6 2088 2086,
  .inc 1 2087, .jump 2085, .jump 2079, .dec 7 2093 2090, .inc 1 2091, .inc 1 2092,
  .jump 2089, .dec 1 2096 2094, .inc 6 2095, .jump 2093, .dec 2 2099 2097, .inc 1 2098,
  .jump 2096, .dec 1 2103 2100, .inc 7 2101, .inc 6 2102, .jump 2099, .dec 6 2109 2104]

def mid43 : List Instruction := [
  .inc 7 2105, .dec 6 2108 2106, .inc 1 2107, .jump 2105, .jump 2099, .dec 7 2112 2110,
  .inc 2 2111, .jump 2109, .inc 1 2113, .inc 1 2114, .inc 1 2115, .dec 1 2118 2116,
  .inc 6 2117, .jump 2115, .dec 2 2121 2119, .inc 1 2120, .jump 2118, .dec 1 2125 2122,
  .inc 7 2123, .inc 6 2124, .jump 2121, .dec 6 2131 2126, .inc 7 2127, .dec 6 2130 2128,
  .inc 1 2129, .jump 2127, .jump 2121, .dec 7 2134 2132, .inc 2 2133, .jump 2131,
  .inc 1 2135, .inc 1 2136, .inc 1 2137, .dec 1 2140 2138, .inc 6 2139, .jump 2137,
  .dec 2 2143 2141, .inc 1 2142, .jump 2140, .dec 1 2147 2144, .inc 7 2145, .inc 6 2146,
  .jump 2143, .dec 6 2153 2148, .inc 7 2149, .dec 6 2152 2150, .inc 1 2151, .jump 2149]

def mid44 : List Instruction := [
  .jump 2143, .dec 7 2156 2154, .inc 2 2155, .jump 2153, .dec 4 2160 2157, .inc 6 2158,
  .inc 1 2159, .jump 2156, .dec 6 2163 2161, .inc 4 2162, .jump 2160, .dec 2 2171 2164,
  .inc 7 2165, .dec 6 2167 2166, .jump 2170, .dec 7 2170 2168, .inc 6 2169, .jump 2167,
  .jump 2163, .dec 7 2174 2172, .inc 2 2173, .jump 2171, .dec 1 2178 2175, .inc 7 2176,
  .inc 6 2177, .jump 2174, .dec 6 2184 2179, .inc 7 2180, .dec 6 2183 2181, .inc 1 2182,
  .jump 2180, .jump 2174, .dec 7 2188 2185, .inc 1 2186, .inc 1 2187, .jump 2184,
  .inc 1 2189, .dec 2 2197 2190, .inc 7 2191, .dec 6 2193 2192, .jump 2196, .dec 7 2196 2194,
  .inc 6 2195, .jump 2193, .jump 2189, .dec 7 2200 2198, .inc 2 2199, .jump 2197]

def mid45 : List Instruction := [
  .dec 1 2204 2201, .inc 7 2202, .inc 6 2203, .jump 2200, .dec 6 2210 2205, .inc 7 2206,
  .dec 6 2209 2207, .inc 1 2208, .jump 2206, .jump 2200, .dec 7 2214 2211, .inc 1 2212,
  .inc 1 2213, .jump 2210, .inc 1 2215, .dec 1 2218 2216, .inc 6 2217, .jump 2215,
  .dec 2 2221 2219, .inc 1 2220, .jump 2218, .dec 1 2225 2222, .inc 7 2223, .inc 6 2224,
  .jump 2221, .dec 6 2231 2226, .inc 7 2227, .dec 6 2230 2228, .inc 1 2229, .jump 2227,
  .jump 2221, .dec 7 2234 2232, .inc 2 2233, .jump 2231, .dec 2 2242 2235, .inc 7 2236,
  .dec 6 2238 2237, .jump 2241, .dec 7 2241 2239, .inc 6 2240, .jump 2238, .jump 2234,
  .dec 7 2245 2243, .inc 2 2244, .jump 2242, .dec 1 2249 2246, .inc 7 2247, .inc 6 2248]

def mid46 : List Instruction := [
  .jump 2245, .dec 6 2255 2250, .inc 7 2251, .dec 6 2254 2252, .inc 1 2253, .jump 2251,
  .jump 2245, .dec 7 2259 2256, .inc 1 2257, .inc 1 2258, .jump 2255, .inc 1 2260,
  .dec 1 2263 2261, .inc 6 2262, .jump 2260, .dec 2 2266 2264, .inc 1 2265, .jump 2263,
  .dec 1 2270 2267, .inc 7 2268, .inc 6 2269, .jump 2266, .dec 6 2276 2271, .inc 7 2272,
  .dec 6 2275 2273, .inc 1 2274, .jump 2272, .jump 2266, .dec 7 2279 2277, .inc 2 2278,
  .jump 2276, .inc 1 2280, .inc 1 2281, .inc 1 2282, .dec 1 2285 2283, .inc 6 2284,
  .jump 2282, .dec 2 2288 2286, .inc 1 2287, .jump 2285, .dec 1 2292 2289, .inc 7 2290,
  .inc 6 2291, .jump 2288, .dec 6 2298 2293, .inc 7 2294, .dec 6 2297 2295, .inc 1 2296]

def mid47 : List Instruction := [
  .jump 2294, .jump 2288, .dec 7 2301 2299, .inc 2 2300, .jump 2298, .dec 4 2305 2302,
  .inc 6 2303, .inc 1 2304, .jump 2301, .dec 6 2308 2306, .inc 4 2307, .jump 2305,
  .dec 2 2316 2309, .inc 7 2310, .dec 6 2312 2311, .jump 2315, .dec 7 2315 2313, .inc 6 2314,
  .jump 2312, .jump 2308, .dec 7 2319 2317, .inc 2 2318, .jump 2316, .dec 1 2323 2320,
  .inc 7 2321, .inc 6 2322, .jump 2319, .dec 6 2329 2324, .inc 7 2325, .dec 6 2328 2326,
  .inc 1 2327, .jump 2325, .jump 2319, .dec 7 2333 2330, .inc 1 2331, .inc 1 2332,
  .jump 2329, .inc 1 2334, .dec 2 2342 2335, .inc 7 2336, .dec 6 2338 2337, .jump 2341,
  .dec 7 2341 2339, .inc 6 2340, .jump 2338, .jump 2334, .dec 7 2345 2343, .inc 2 2344]

def mid48 : List Instruction := [
  .jump 2342, .dec 1 2349 2346, .inc 7 2347, .inc 6 2348, .jump 2345, .dec 6 2355 2350,
  .inc 7 2351, .dec 6 2354 2352, .inc 1 2353, .jump 2351, .jump 2345, .dec 7 2359 2356,
  .inc 1 2357, .inc 1 2358, .jump 2355, .inc 1 2360, .dec 1 2363 2361, .inc 6 2362,
  .jump 2360, .dec 2 2366 2364, .inc 1 2365, .jump 2363, .dec 1 2370 2367, .inc 7 2368,
  .inc 6 2369, .jump 2366, .dec 6 2376 2371, .inc 7 2372, .dec 6 2375 2373, .inc 1 2374,
  .jump 2372, .jump 2366, .dec 7 2379 2377, .inc 2 2378, .jump 2376, .dec 4 2383 2380,
  .inc 6 2381, .inc 1 2382, .jump 2379, .dec 6 2386 2384, .inc 4 2385, .jump 2383,
  .dec 1 2389 2387, .inc 6 2388, .jump 2386, .dec 2 2392 2390, .inc 1 2391, .jump 2389]

def mid49 : List Instruction := [
  .dec 1 2396 2393, .inc 7 2394, .inc 6 2395, .jump 2392, .dec 6 2402 2397, .inc 7 2398,
  .dec 6 2401 2399, .inc 1 2400, .jump 2398, .jump 2392, .dec 7 2405 2403, .inc 2 2404,
  .jump 2402, .dec 3 2409 2406, .inc 6 2407, .inc 1 2408, .jump 2405, .dec 6 2412 2410,
  .inc 3 2411, .jump 2409, .dec 2 2420 2413, .inc 7 2414, .dec 6 2416 2415, .jump 2419,
  .dec 7 2419 2417, .inc 6 2418, .jump 2416, .jump 2412, .dec 7 2423 2421, .inc 2 2422,
  .jump 2420, .dec 1 2427 2424, .inc 7 2425, .inc 6 2426, .jump 2423, .dec 6 2433 2428,
  .inc 7 2429, .dec 6 2432 2430, .inc 1 2431, .jump 2429, .jump 2423, .dec 7 2437 2434,
  .inc 1 2435, .inc 1 2436, .jump 2433, .inc 1 2438, .dec 1 2441 2439, .inc 6 2440]

def mid50 : List Instruction := [
  .jump 2438, .dec 2 2444 2442, .inc 1 2443, .jump 2441, .dec 1 2448 2445, .inc 7 2446,
  .inc 6 2447, .jump 2444, .dec 6 2454 2449, .inc 7 2450, .dec 6 2453 2451, .inc 1 2452,
  .jump 2450, .jump 2444, .dec 7 2457 2455, .inc 2 2456, .jump 2454, .dec 3 2461 2458,
  .inc 6 2459, .inc 1 2460, .jump 2457, .dec 6 2464 2462, .inc 3 2463, .jump 2461,
  .dec 1 2467 2465, .inc 6 2466, .jump 2464, .dec 2 2470 2468, .inc 1 2469, .jump 2467,
  .dec 1 2474 2471, .inc 7 2472, .inc 6 2473, .jump 2470, .dec 6 2480 2475, .inc 7 2476,
  .dec 6 2479 2477, .inc 1 2478, .jump 2476, .jump 2470, .dec 7 2483 2481, .inc 2 2482,
  .jump 2480, .dec 5 2487 2484, .inc 6 2485, .inc 1 2486, .jump 2483, .dec 6 2490 2488]

def mid51 : List Instruction := [
  .inc 5 2489, .jump 2487, .dec 2 2498 2491, .inc 7 2492, .dec 6 2494 2493, .jump 2497,
  .dec 7 2497 2495, .inc 6 2496, .jump 2494, .jump 2490, .dec 7 2501 2499, .inc 2 2500,
  .jump 2498, .dec 1 2505 2502, .inc 7 2503, .inc 6 2504, .jump 2501, .dec 6 2511 2506,
  .inc 7 2507, .dec 6 2510 2508, .inc 1 2509, .jump 2507, .jump 2501, .dec 7 2515 2512,
  .inc 1 2513, .inc 1 2514, .jump 2511, .inc 1 2516, .dec 1 2519 2517, .inc 6 2518,
  .jump 2516, .dec 2 2522 2520, .inc 1 2521, .jump 2519, .dec 1 2526 2523, .inc 7 2524,
  .inc 6 2525, .jump 2522, .dec 6 2532 2527, .inc 7 2528, .dec 6 2531 2529, .inc 1 2530,
  .jump 2528, .jump 2522, .dec 7 2535 2533, .inc 2 2534, .jump 2532, .dec 4 2539 2536]

def mid52 : List Instruction := [
  .inc 6 2537, .inc 1 2538, .jump 2535, .dec 6 2542 2540, .inc 4 2541, .jump 2539,
  .dec 1 2545 2543, .inc 6 2544, .jump 2542, .dec 2 2548 2546, .inc 1 2547, .jump 2545,
  .dec 1 2552 2549, .inc 7 2550, .inc 6 2551, .jump 2548, .dec 6 2558 2553, .inc 7 2554,
  .dec 6 2557 2555, .inc 1 2556, .jump 2554, .jump 2548, .dec 7 2561 2559, .inc 2 2560,
  .jump 2558, .dec 5 2565 2562, .inc 6 2563, .inc 1 2564, .jump 2561, .dec 6 2568 2566,
  .inc 5 2567, .jump 2565, .dec 2 2576 2569, .inc 7 2570, .dec 6 2572 2571, .jump 2575,
  .dec 7 2575 2573, .inc 6 2574, .jump 2572, .jump 2568, .dec 7 2579 2577, .inc 2 2578,
  .jump 2576, .dec 1 2583 2580, .inc 7 2581, .inc 6 2582, .jump 2579, .dec 6 2589 2584]

def mid53 : List Instruction := [
  .inc 7 2585, .dec 6 2588 2586, .inc 1 2587, .jump 2585, .jump 2579, .dec 7 2593 2590,
  .inc 1 2591, .inc 1 2592, .jump 2589, .inc 1 2594, .dec 2 2602 2595, .inc 7 2596,
  .dec 6 2598 2597, .jump 2601, .dec 7 2601 2599, .inc 6 2600, .jump 2598, .jump 2594,
  .dec 7 2605 2603, .inc 2 2604, .jump 2602, .dec 1 2609 2606, .inc 7 2607, .inc 6 2608,
  .jump 2605, .dec 6 2615 2610, .inc 7 2611, .dec 6 2614 2612, .inc 1 2613, .jump 2611,
  .jump 2605, .dec 7 2619 2616, .inc 1 2617, .inc 1 2618, .jump 2615, .inc 1 2620,
  .dec 2 2628 2621, .inc 7 2622, .dec 6 2624 2623, .jump 2627, .dec 7 2627 2625, .inc 6 2626,
  .jump 2624, .jump 2620, .dec 7 2631 2629, .inc 2 2630, .jump 2628, .dec 1 2635 2632]

def mid54 : List Instruction := [
  .inc 7 2633, .inc 6 2634, .jump 2631, .dec 6 2641 2636, .inc 7 2637, .dec 6 2640 2638,
  .inc 1 2639, .jump 2637, .jump 2631, .dec 7 2645 2642, .inc 1 2643, .inc 1 2644,
  .jump 2641, .dec 1 2648 2646, .inc 6 2647, .jump 2645, .dec 2 2651 2649, .inc 1 2650,
  .jump 2648, .dec 1 2655 2652, .inc 7 2653, .inc 6 2654, .jump 2651, .dec 6 2661 2656,
  .inc 7 2657, .dec 6 2660 2658, .inc 1 2659, .jump 2657, .jump 2651, .dec 7 2664 2662,
  .inc 2 2663, .jump 2661, .dec 5 2668 2665, .inc 6 2666, .inc 1 2667, .jump 2664,
  .dec 6 2671 2669, .inc 5 2670, .jump 2668, .dec 1 2674 2672, .inc 6 2673, .jump 2671,
  .dec 2 2677 2675, .inc 1 2676, .jump 2674, .dec 1 2681 2678, .inc 7 2679, .inc 6 2680]

def mid55 : List Instruction := [
  .jump 2677, .dec 6 2687 2682, .inc 7 2683, .dec 6 2686 2684, .inc 1 2685, .jump 2683,
  .jump 2677, .dec 7 2690 2688, .inc 2 2689, .jump 2687, .dec 4 2694 2691, .inc 6 2692,
  .inc 1 2693, .jump 2690, .dec 6 2697 2695, .inc 4 2696, .jump 2694, .dec 1 2700 2698,
  .inc 6 2699, .jump 2697, .dec 2 2703 2701, .inc 1 2702, .jump 2700, .dec 1 2707 2704,
  .inc 7 2705, .inc 6 2706, .jump 2703, .dec 6 2713 2708, .inc 7 2709, .dec 6 2712 2710,
  .inc 1 2711, .jump 2709, .jump 2703, .dec 7 2716 2714, .inc 2 2715, .jump 2713,
  .dec 5 2720 2717, .inc 6 2718, .inc 1 2719, .jump 2716, .dec 6 2723 2721, .inc 5 2722,
  .jump 2720, .dec 2 2731 2724, .inc 7 2725, .dec 6 2727 2726, .jump 2730, .dec 7 2730 2728]

def mid56 : List Instruction := [
  .inc 6 2729, .jump 2727, .jump 2723, .dec 7 2734 2732, .inc 2 2733, .jump 2731,
  .dec 1 2738 2735, .inc 7 2736, .inc 6 2737, .jump 2734, .dec 6 2744 2739, .inc 7 2740,
  .dec 6 2743 2741, .inc 1 2742, .jump 2740, .jump 2734, .dec 7 2748 2745, .inc 1 2746,
  .inc 1 2747, .jump 2744, .inc 1 2749, .inc 1 2750, .dec 2 2758 2751, .inc 7 2752,
  .dec 6 2754 2753, .jump 2757, .dec 7 2757 2755, .inc 6 2756, .jump 2754, .jump 2750,
  .dec 7 2761 2759, .inc 2 2760, .jump 2758, .dec 1 2765 2762, .inc 7 2763, .inc 6 2764,
  .jump 2761, .dec 6 2771 2766, .inc 7 2767, .dec 6 2770 2768, .inc 1 2769, .jump 2767,
  .jump 2761, .dec 7 2775 2772, .inc 1 2773, .inc 1 2774, .jump 2771, .inc 1 2776]

def mid57 : List Instruction := [
  .dec 1 2779 2777, .inc 6 2778, .jump 2776, .dec 2 2782 2780, .inc 1 2781, .jump 2779,
  .dec 1 2786 2783, .inc 7 2784, .inc 6 2785, .jump 2782, .dec 6 2792 2787, .inc 7 2788,
  .dec 6 2791 2789, .inc 1 2790, .jump 2788, .jump 2782, .dec 7 2795 2793, .inc 2 2794,
  .jump 2792, .dec 4 2799 2796, .inc 6 2797, .inc 1 2798, .jump 2795, .dec 6 2802 2800,
  .inc 4 2801, .jump 2799, .dec 1 2805 2803, .inc 6 2804, .jump 2802, .dec 2 2808 2806,
  .inc 1 2807, .jump 2805, .dec 1 2812 2809, .inc 7 2810, .inc 6 2811, .jump 2808,
  .dec 6 2818 2813, .inc 7 2814, .dec 6 2817 2815, .inc 1 2816, .jump 2814, .jump 2808,
  .dec 7 2821 2819, .inc 2 2820, .jump 2818, .dec 4 2825 2822, .inc 6 2823, .inc 1 2824]

def mid58 : List Instruction := [
  .jump 2821, .dec 6 2828 2826, .inc 4 2827, .jump 2825, .dec 1 2831 2829, .inc 6 2830,
  .jump 2828, .dec 2 2834 2832, .inc 1 2833, .jump 2831, .dec 1 2838 2835, .inc 7 2836,
  .inc 6 2837, .jump 2834, .dec 6 2844 2839, .inc 7 2840, .dec 6 2843 2841, .inc 1 2842,
  .jump 2840, .jump 2834, .dec 7 2847 2845, .inc 2 2846, .jump 2844, .dec 5 2851 2848,
  .inc 6 2849, .inc 1 2850, .jump 2847, .dec 6 2854 2852, .inc 5 2853, .jump 2851,
  .dec 2 2862 2855, .inc 7 2856, .dec 6 2858 2857, .jump 2861, .dec 7 2861 2859, .inc 6 2860,
  .jump 2858, .jump 2854, .dec 7 2865 2863, .inc 2 2864, .jump 2862, .dec 1 2869 2866,
  .inc 7 2867, .inc 6 2868, .jump 2865, .dec 6 2875 2870, .inc 7 2871, .dec 6 2874 2872]

def mid59 : List Instruction := [
  .inc 1 2873, .jump 2871, .jump 2865, .dec 7 2879 2876, .inc 1 2877, .inc 1 2878,
  .jump 2875, .inc 1 2880, .inc 1 2881, .dec 2 2889 2882, .inc 7 2883, .dec 6 2885 2884,
  .jump 2888, .dec 7 2888 2886, .inc 6 2887, .jump 2885, .jump 2881, .dec 7 2892 2890,
  .inc 2 2891, .jump 2889, .dec 1 2896 2893, .inc 7 2894, .inc 6 2895, .jump 2892,
  .dec 6 2902 2897, .inc 7 2898, .dec 6 2901 2899, .inc 1 2900, .jump 2898, .jump 2892,
  .dec 7 2906 2903, .inc 1 2904, .inc 1 2905, .jump 2902, .inc 1 2907, .dec 2 2915 2908,
  .inc 7 2909, .dec 6 2911 2910, .jump 2914, .dec 7 2914 2912, .inc 6 2913, .jump 2911,
  .jump 2907, .dec 7 2918 2916, .inc 2 2917, .jump 2915, .dec 1 2922 2919, .inc 7 2920]

def mid60 : List Instruction := [
  .inc 6 2921, .jump 2918, .dec 6 2928 2923, .inc 7 2924, .dec 6 2927 2925, .inc 1 2926,
  .jump 2924, .jump 2918, .dec 7 2932 2929, .inc 1 2930, .inc 1 2931, .jump 2928,
  .inc 1 2933, .dec 1 2936 2934, .inc 6 2935, .jump 2933, .dec 2 2939 2937, .inc 1 2938,
  .jump 2936, .dec 1 2943 2940, .inc 7 2941, .inc 6 2942, .jump 2939, .dec 6 2949 2944,
  .inc 7 2945, .dec 6 2948 2946, .inc 1 2947, .jump 2945, .jump 2939, .dec 7 2952 2950,
  .inc 2 2951, .jump 2949, .dec 4 2956 2953, .inc 6 2954, .inc 1 2955, .jump 2952,
  .dec 6 2959 2957, .inc 4 2958, .jump 2956, .dec 1 2962 2960, .inc 6 2961, .jump 2959,
  .dec 2 2965 2963, .inc 1 2964, .jump 2962, .dec 1 2969 2966, .inc 7 2967, .inc 6 2968]

def mid61 : List Instruction := [
  .jump 2965, .dec 6 2975 2970, .inc 7 2971, .dec 6 2974 2972, .inc 1 2973, .jump 2971,
  .jump 2965, .dec 7 2978 2976, .inc 2 2977, .jump 2975, .dec 5 2982 2979, .inc 6 2980,
  .inc 1 2981, .jump 2978, .dec 6 2985 2983, .inc 5 2984, .jump 2982, .dec 2 2993 2986,
  .inc 7 2987, .dec 6 2989 2988, .jump 2992, .dec 7 2992 2990, .inc 6 2991, .jump 2989,
  .jump 2985, .dec 7 2996 2994, .inc 2 2995, .jump 2993, .dec 1 3000 2997, .inc 7 2998,
  .inc 6 2999, .jump 2996, .dec 6 3006 3001, .inc 7 3002, .dec 6 3005 3003, .inc 1 3004,
  .jump 3002, .jump 2996, .dec 7 3010 3007, .inc 1 3008, .inc 1 3009, .jump 3006,
  .inc 1 3011, .dec 2 3019 3012, .inc 7 3013, .dec 6 3015 3014, .jump 3018, .dec 7 3018 3016]

def mid62 : List Instruction := [
  .inc 6 3017, .jump 3015, .jump 3011, .dec 7 3022 3020, .inc 2 3021, .jump 3019,
  .dec 1 3026 3023, .inc 7 3024, .inc 6 3025, .jump 3022, .dec 6 3032 3027, .inc 7 3028,
  .dec 6 3031 3029, .inc 1 3030, .jump 3028, .jump 3022, .dec 7 3036 3033, .inc 1 3034,
  .inc 1 3035, .jump 3032, .dec 1 3039 3037, .inc 6 3038, .jump 3036, .dec 2 3042 3040,
  .inc 1 3041, .jump 3039, .dec 1 3046 3043, .inc 7 3044, .inc 6 3045, .jump 3042,
  .dec 6 3052 3047, .inc 7 3048, .dec 6 3051 3049, .inc 1 3050, .jump 3048, .jump 3042,
  .dec 7 3055 3053, .inc 2 3054, .jump 3052, .dec 3 3059 3056, .inc 6 3057, .inc 1 3058,
  .jump 3055, .dec 6 3062 3060, .inc 3 3061, .jump 3059, .dec 1 3065 3063, .inc 6 3064]

def mid63 : List Instruction := [
  .jump 3062, .dec 2 3068 3066, .inc 1 3067, .jump 3065, .dec 1 3072 3069, .inc 7 3070,
  .inc 6 3071, .jump 3068, .dec 6 3078 3073, .inc 7 3074, .dec 6 3077 3075, .inc 1 3076,
  .jump 3074, .jump 3068, .dec 7 3081 3079, .inc 2 3080, .jump 3078, .dec 5 3085 3082,
  .inc 6 3083, .inc 1 3084, .jump 3081, .dec 6 3088 3086, .inc 5 3087, .jump 3085,
  .dec 2 3096 3089, .inc 7 3090, .dec 6 3092 3091, .jump 3095, .dec 7 3095 3093, .inc 6 3094,
  .jump 3092, .jump 3088, .dec 7 3099 3097, .inc 2 3098, .jump 3096, .dec 1 3103 3100,
  .inc 7 3101, .inc 6 3102, .jump 3099, .dec 6 3109 3104, .inc 7 3105, .dec 6 3108 3106,
  .inc 1 3107, .jump 3105, .jump 3099, .dec 7 3113 3110, .inc 1 3111, .inc 1 3112]

def mid64 : List Instruction := [
  .jump 3109, .inc 1 3114, .dec 1 3117 3115, .inc 6 3116, .jump 3114, .dec 2 3120 3118,
  .inc 1 3119, .jump 3117, .dec 1 3124 3121, .inc 7 3122, .inc 6 3123, .jump 3120,
  .dec 6 3130 3125, .inc 7 3126, .dec 6 3129 3127, .inc 1 3128, .jump 3126, .jump 3120,
  .dec 7 3133 3131, .inc 2 3132, .jump 3130, .dec 4 3137 3134, .inc 6 3135, .inc 1 3136,
  .jump 3133, .dec 6 3140 3138, .inc 4 3139, .jump 3137, .dec 1 3143 3141, .inc 6 3142,
  .jump 3140, .dec 2 3146 3144, .inc 1 3145, .jump 3143, .dec 1 3150 3147, .inc 7 3148,
  .inc 6 3149, .jump 3146, .dec 6 3156 3151, .inc 7 3152, .dec 6 3155 3153, .inc 1 3154,
  .jump 3152, .jump 3146, .dec 7 3159 3157, .inc 2 3158, .jump 3156, .dec 3 3163 3160]

def mid65 : List Instruction := [
  .inc 6 3161, .inc 1 3162, .jump 3159, .dec 6 3166 3164, .inc 3 3165, .jump 3163,
  .dec 2 3174 3167, .inc 7 3168, .dec 6 3170 3169, .jump 3173, .dec 7 3173 3171, .inc 6 3172,
  .jump 3170, .jump 3166, .dec 7 3177 3175, .inc 2 3176, .jump 3174, .dec 1 3181 3178,
  .inc 7 3179, .inc 6 3180, .jump 3177, .dec 6 3187 3182, .inc 7 3183, .dec 6 3186 3184,
  .inc 1 3185, .jump 3183, .jump 3177, .dec 7 3191 3188, .inc 1 3189, .inc 1 3190,
  .jump 3187, .inc 1 3192, .dec 1 3195 3193, .inc 6 3194, .jump 3192, .dec 2 3198 3196,
  .inc 1 3197, .jump 3195, .dec 1 3202 3199, .inc 7 3200, .inc 6 3201, .jump 3198,
  .dec 6 3208 3203, .inc 7 3204, .dec 6 3207 3205, .inc 1 3206, .jump 3204, .jump 3198]

def mid66 : List Instruction := [
  .dec 7 3211 3209, .inc 2 3210, .jump 3208, .dec 4 3215 3212, .inc 6 3213, .inc 1 3214,
  .jump 3211, .dec 6 3218 3216, .inc 4 3217, .jump 3215, .dec 1 3221 3219, .inc 6 3220,
  .jump 3218, .dec 2 3224 3222, .inc 1 3223, .jump 3221, .dec 1 3228 3225, .inc 7 3226,
  .inc 6 3227, .jump 3224, .dec 6 3234 3229, .inc 7 3230, .dec 6 3233 3231, .inc 1 3232,
  .jump 3230, .jump 3224, .dec 7 3237 3235, .inc 2 3236, .jump 3234, .dec 5 3241 3238,
  .inc 6 3239, .inc 1 3240, .jump 3237, .dec 6 3244 3242, .inc 5 3243, .jump 3241,
  .dec 2 3252 3245, .inc 7 3246, .dec 6 3248 3247, .jump 3251, .dec 7 3251 3249, .inc 6 3250,
  .jump 3248, .jump 3244, .dec 7 3255 3253, .inc 2 3254, .jump 3252, .dec 1 3259 3256]

def mid67 : List Instruction := [
  .inc 7 3257, .inc 6 3258, .jump 3255, .dec 6 3265 3260, .inc 7 3261, .dec 6 3264 3262,
  .inc 1 3263, .jump 3261, .jump 3255, .dec 7 3269 3266, .inc 1 3267, .inc 1 3268,
  .jump 3265, .inc 1 3270, .dec 2 3278 3271, .inc 7 3272, .dec 6 3274 3273, .jump 3277,
  .dec 7 3277 3275, .inc 6 3276, .jump 3274, .jump 3270, .dec 7 3281 3279, .inc 2 3280,
  .jump 3278, .dec 1 3285 3282, .inc 7 3283, .inc 6 3284, .jump 3281, .dec 6 3291 3286,
  .inc 7 3287, .dec 6 3290 3288, .inc 1 3289, .jump 3287, .jump 3281, .dec 7 3295 3292,
  .inc 1 3293, .inc 1 3294, .jump 3291, .inc 1 3296, .dec 2 3304 3297, .inc 7 3298,
  .dec 6 3300 3299, .jump 3303, .dec 7 3303 3301, .inc 6 3302, .jump 3300, .jump 3296]

def mid68 : List Instruction := [
  .dec 7 3307 3305, .inc 2 3306, .jump 3304, .dec 1 3311 3308, .inc 7 3309, .inc 6 3310,
  .jump 3307, .dec 6 3317 3312, .inc 7 3313, .dec 6 3316 3314, .inc 1 3315, .jump 3313,
  .jump 3307, .dec 7 3321 3318, .inc 1 3319, .inc 1 3320, .jump 3317, .dec 4 3323 3322,
  .jump 3321, .dec 5 3325 3324, .jump 3323]

def mid : List Instruction := [mid0, mid1, mid2, mid3, mid4, mid5, mid6, mid7, mid8, mid9, mid10, mid11, mid12, mid13, mid14, mid15, mid16, mid17, mid18, mid19, mid20, mid21, mid22, mid23, mid24, mid25, mid26, mid27, mid28, mid29, mid30, mid31, mid32, mid33, mid34, mid35, mid36, mid37, mid38, mid39, mid40, mid41, mid42, mid43, mid44, mid45, mid46, mid47, mid48, mid49, mid50, mid51, mid52, mid53, mid54, mid55, mid56, mid57, mid58, mid59, mid60, mid61, mid62, mid63, mid64, mid65, mid66, mid67, mid68].flatten
def post0 : List Instruction := [
  .jump 39, .dec 4 3353 3327, .dec 1 3330 3328, .inc 6 3329, .jump 3327, .dec 2 3333 3331,
  .inc 1 3332, .jump 3330, .dec 1 3337 3334, .inc 7 3335, .inc 6 3336, .jump 3333,
  .dec 6 3343 3338, .inc 7 3339, .dec 6 3342 3340, .inc 1 3341, .jump 3339, .jump 3333,
  .dec 7 3346 3344, .inc 2 3345, .jump 3343, .dec 5 3350 3347, .inc 6 3348, .inc 1 3349,
  .jump 3346, .dec 6 3353 3351, .inc 5 3352, .jump 3350, .dec 5 3357 3354, .dec 5 3357 3355,
  .dec 5 3357 3356, .decHalt 5 3357, .dec 5 3359 3358, .jump 3357, .dec 2 3367 3360, .inc 7 3361,
  .dec 6 3363 3362, .jump 3366, .dec 7 3366 3364, .inc 6 3365, .jump 3363, .jump 3359,
  .dec 7 3370 3368, .inc 2 3369, .jump 3367, .dec 6 3373 3371, .inc 5 3372, .jump 3370]

def post1 : List Instruction := [
  .jump 0, .dec 1 3377 3375, .inc 6 3376, .jump 3374, .dec 2 3380 3378, .inc 1 3379,
  .jump 3377, .dec 1 3384 3381, .inc 7 3382, .inc 6 3383, .jump 3380, .dec 6 3390 3385,
  .inc 7 3386, .dec 6 3389 3387, .inc 1 3388, .jump 3386, .jump 3380, .dec 7 3393 3391,
  .inc 2 3392, .jump 3390, .dec 4 3397 3394, .inc 6 3395, .inc 1 3396, .jump 3393,
  .dec 6 3400 3398, .inc 4 3399, .jump 3397, .dec 2 3408 3401, .inc 7 3402, .dec 6 3404 3403,
  .jump 3407, .dec 7 3407 3405, .inc 6 3406, .jump 3404, .jump 3400, .dec 7 3411 3409,
  .inc 2 3410, .jump 3408, .dec 1 3415 3412, .inc 7 3413, .inc 6 3414, .jump 3411,
  .dec 6 3421 3416, .inc 7 3417, .dec 6 3420 3418, .inc 1 3419, .jump 3417, .jump 3411]

def post2 : List Instruction := [
  .dec 7 3425 3422, .inc 1 3423, .inc 1 3424, .jump 3421, .dec 1 3428 3426, .inc 6 3427,
  .jump 3425, .dec 6 3435 3429, .dec 5 3431 3430, .jump 3428, .inc 5 3432, .dec 6 3435 3433,
  .inc 5 3434, .jump 3432, .dec 5 3437 3436, .jump 3444, .dec 4 3441 3438, .inc 6 3439,
  .inc 1 3440, .jump 3437, .dec 6 3444 3442, .inc 4 3443, .jump 3441, .dec 5 0 3445,
  .jump 3444]

def post : List Instruction := [post0, post1, post2].flatten
def program (pc : Nat) : Instruction :=
  if pc < 40 then pre.getD pc .halt else if pc < 3325 then mid.getD (pc-40) .halt else post.getD (pc-3325) (.jump pc)

theorem mid_eq_compile : mid = compile C200.batchCode 40 3325 [] [] := by rfl

theorem mid_length : mid.length = 3285 := by decide

theorem batch_embedded : Embedded program C200.batchCode 40 3325 [] [] := by
  intro i hi
  have eqsize : C200.batchCode.size = 3285 := by rw [← compile_length C200.batchCode 40 3325 [] [], ← mid_eq_compile, mid_length]
  have ha : ¬ 40+i < 40 := by omega
  have hb : 40+i < 3325 := by omega
  simp only [program,if_neg ha,if_pos hb,Nat.add_sub_cancel_left]
  rw [mid_eq_compile, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa only [compile_length] using hi)]
  rfl

theorem selected_batch (n t stack c u v y delta tail : Nat) :
    Reaches program ⟨40,Frame.regs ⟨n,t,stack,c,u,v,pair y (pair delta tail)⟩⟩
      (some ⟨3325,(save ⟨n,t,stack,c,0,0,tail⟩ (C200.rowList (u+delta) (v+y) c u)).regs⟩) :=
  (C200.batch_eval n t stack c u v y delta tail).compiled program 40 3325 [] [] batch_embedded

end C200.Literal
#print axioms C200.Literal.selected_batch
